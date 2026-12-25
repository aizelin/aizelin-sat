(* Moteur CDCL non fiable : deux littéraux surveillés, 1-UIP, VSIDS, phases, redémarrages de Luby.
   Le noyau vérifié recontrôle chaque réponse : seuls comptent la vitesse et le respect du protocole.
   Suppression (aux redémarrages, seulement si [deletion] ; non par défaut) : la moitié des clauses apprises de plus grand LBD ; les clauses binaires,
   de LBD <= 2 et les raisons du niveau 0 sont gardées. Le noyau refuse toute suppression d'une clause raison ou d'entrée.
   Littéral interne : 2*v (positif) ou 2*v+1 (négatif) ; [l lxor 1] est la négation, [l lsr 1] la variable. *)

type answer =
  | Unit of int * int
  | Decide of int
  | Conflict of int * int list * int list * int
  | Restart of int list   (* identifiants de clauses apprises à oublier *)
  | Stop

type event =
  | Assign of int * int * int option
  | Backjump of int
  | Learn of int * int list
  | Reject

let restart_unit = 100
let var_decay = 0.95
let reduce_first = 2000   (* clauses apprises présentes avant la première suppression *)
let reduce_step = 300     (* relèvement du seuil après chaque suppression *)

type t = {
  mutable nv : int;
  (* indexés par littéral *)
  mutable value : int array;        (* 1 vrai, -1 faux, 0 libre *)
  mutable wdata : int array array;  (* paires (index de clause, littéral bloqueur) *)
  mutable wlen : int array;         (* nombre de paires *)
  (* indexés par variable *)
  mutable level : int array;
  mutable reason : int array;       (* index de clause, -1 : décision ou libre *)
  mutable tpos : int array;         (* position dans la trace *)
  mutable phase : int array;        (* bit de signe sauvegardé *)
  mutable occurs : bool array;      (* présente dans une clause : seule une telle variable est décidée *)
  mutable act : float array;
  mutable heap : int array;         (* tas max sur [act] *)
  mutable hpos : int array;         (* place dans le tas, -1 si absente *)
  mutable hsize : int;
  mutable mark : int array;         (* marques datées par [stamp] *)
  mutable stamp : int;
  (* trace, copie de celle du noyau *)
  mutable trail : int array;
  mutable tlen : int;
  mutable qhead : int;              (* prochain littéral à propager *)
  mutable wpos : int;               (* reprise dans sa liste de surveillance *)
  (* clauses ; les littéraux 0 et 1 sont les surveillés *)
  mutable cls : int array array;
  mutable cid : int array;          (* index -> identifiant du noyau *)
  mutable ncls : int;
  ids : (int, int) Hashtbl.t;       (* identifiant -> index *)
  mutable units : int array;        (* clauses de 0 ou 1 littéral *)
  mutable nunits : int;
  mutable ucur : int;               (* avant : unitaires satisfaites au niveau 0 *)
  mutable pending : int list;       (* clauses ajoutées déjà unitaires ou falsifiées *)
  mutable var_inc : float;
  mutable since_restart : int;
  mutable limit : int;
  mutable conflicts : int;
  mutable decisions : int;
  mutable propagations : int;
  mutable restarts : int;
  mutable rejects : int;
  (* suppression *)
  deletion : bool;                  (* faux : rien n'est retiré, [Restart []] *)
  mutable lbd : int array;          (* index -> niveaux distincts ; -1 : clause d'entrée ou supprimée *)
  mutable started : bool;           (* faux pendant l'annonce des clauses d'entrée *)
  mutable nlearnt : int;            (* clauses apprises présentes *)
  mutable max_learnt : int;         (* seuil de la prochaine suppression *)
  mutable deleted : int;
}

let of_dimacs d = if d > 0 then 2 * d else 1 - 2 * d
let to_dimacs l = if l land 1 = 0 then l lsr 1 else - (l lsr 1)

(* ---------- tas VSIDS ---------- *)

let sift_up s i =
  let v = s.heap.(i) in
  let a = s.act.(v) in
  let i = ref i in
  while !i > 0 && a > s.act.(s.heap.((!i - 1) / 2)) do
    let p = (!i - 1) / 2 in
    let w = s.heap.(p) in
    s.heap.(!i) <- w;
    s.hpos.(w) <- !i;
    i := p
  done;
  s.heap.(!i) <- v;
  s.hpos.(v) <- !i

let sift_down s i =
  let v = s.heap.(i) in
  let a = s.act.(v) in
  let i = ref i and fin = ref false in
  while not !fin do
    let c = 2 * !i + 1 in
    if c >= s.hsize then fin := true
    else begin
      let c =
        if c + 1 < s.hsize && s.act.(s.heap.(c + 1)) > s.act.(s.heap.(c)) then c + 1 else c in
      let w = s.heap.(c) in
      if s.act.(w) > a then begin
        s.heap.(!i) <- w;
        s.hpos.(w) <- !i;
        i := c
      end else fin := true
    end
  done;
  s.heap.(!i) <- v;
  s.hpos.(v) <- !i

let heap_insert s v =
  if s.hpos.(v) < 0 then begin
    s.heap.(s.hsize) <- v;
    s.hsize <- s.hsize + 1;
    sift_up s (s.hsize - 1)
  end

let heap_pop s =
  let v = s.heap.(0) in
  s.hsize <- s.hsize - 1;
  s.hpos.(v) <- -1;
  if s.hsize > 0 then begin
    s.heap.(0) <- s.heap.(s.hsize);
    sift_down s 0
  end

let bump s v =
  s.act.(v) <- s.act.(v) +. s.var_inc;
  if s.act.(v) > 1e100 then begin
    for i = 1 to s.nv do s.act.(i) <- s.act.(i) *. 1e-100 done;
    s.var_inc <- s.var_inc *. 1e-100
  end;
  if s.hpos.(v) >= 0 then sift_up s s.hpos.(v)

(* ---------- tables ---------- *)

let resize a n d =
  let b = Array.make n d in
  Array.blit a 0 b 0 (Array.length a);
  b

let ensure_var s v =
  if v > s.nv then begin
    if v >= Array.length s.level then begin
      let n = max (v + 1) (2 * Array.length s.level) in
      s.value <- resize s.value (2 * n) 0;
      s.wdata <- resize s.wdata (2 * n) [||];
      s.wlen <- resize s.wlen (2 * n) 0;
      s.level <- resize s.level n 0;
      s.reason <- resize s.reason n (-1);
      s.tpos <- resize s.tpos n 0;
      s.phase <- resize s.phase n 1;
      s.occurs <- resize s.occurs n false;
      s.act <- resize s.act n 0.0;
      s.heap <- resize s.heap n 0;
      s.hpos <- resize s.hpos n (-1);
      s.mark <- resize s.mark n 0;
      s.trail <- resize s.trail n 0
    end;
    let old = s.nv in
    s.nv <- v;
    for w = old + 1 to v do heap_insert s w done
  end

let create ~deletion ~nvars =
  let s = {
    nv = 0; value = [||]; wdata = [||]; wlen = [||];
    level = [||]; reason = [||]; tpos = [||]; phase = [||]; occurs = [||]; act = [||];
    heap = [||]; hpos = [||]; hsize = 0; mark = [||]; stamp = 0;
    trail = [||]; tlen = 0; qhead = 0; wpos = 0;
    cls = [||]; cid = [||]; ncls = 0; ids = Hashtbl.create 1024;
    units = [||]; nunits = 0; ucur = 0; pending = [];
    var_inc = 1.0; since_restart = 0; limit = restart_unit;
    conflicts = 0; decisions = 0; propagations = 0; restarts = 0; rejects = 0;
    deletion; lbd = [||]; started = false; nlearnt = 0; max_learnt = reduce_first; deleted = 0;
  } in
  ensure_var s nvars;
  s

let watch s l ci blocker =
  let n = s.wlen.(l) in
  let w = s.wdata.(l) in
  let w =
    if 2 * n < Array.length w then w
    else begin
      let w' = resize w (2 * Array.length w + 8) 0 in
      s.wdata.(l) <- w';
      w'
    end in
  w.(2 * n) <- ci;
  w.(2 * n + 1) <- blocker;
  s.wlen.(l) <- n + 1

(* Amène en position [k] le meilleur surveillé : non faux, sinon le faux le plus récent. *)
let pick_watch s c k =
  let rank l = if s.value.(l) >= 0 then max_int else s.tpos.(l lsr 1) in
  let best = ref k and br = ref (rank c.(k)) in
  for j = k + 1 to Array.length c - 1 do
    let r = rank c.(j) in
    if r > !br then begin best := j; br := r end
  done;
  let x = c.(k) in
  c.(k) <- c.(!best);
  c.(!best) <- x

(* Sans doublon de littéral, une variable répétée signale une tautologie. *)
let tautology s c =
  s.stamp <- s.stamp + 1;
  let t = ref false in
  Array.iter
    (fun l ->
       let v = l lsr 1 in
       if s.mark.(v) = s.stamp then t := true else s.mark.(v) <- s.stamp)
    c;
  !t

(* Niveaux de décision distincts ; le littéral à affecter garde son niveau d'avant le retour. *)
let glue s c =
  s.stamp <- s.stamp + 1;
  let n = ref 0 in
  Array.iter
    (fun l ->
       let lv = s.level.(l lsr 1) in
       if s.mark.(lv) <> s.stamp then begin s.mark.(lv) <- s.stamp; incr n end)
    c;
  !n

let add_clause s id lits =
  List.iter (fun d -> ensure_var s (abs d)) lits;
  let c = Array.map of_dimacs (Array.of_list lits) in
  let ci = s.ncls in
  if ci >= Array.length s.cls then begin
    let n = 2 * ci + 64 in
    s.cls <- resize s.cls n [||];
    s.cid <- resize s.cid n 0;
    s.lbd <- resize s.lbd n (-1)
  end;
  if s.started then begin
    s.lbd.(ci) <- glue s c;
    s.nlearnt <- s.nlearnt + 1
  end;
  s.cls.(ci) <- c;
  s.cid.(ci) <- id;
  s.ncls <- ci + 1;
  Hashtbl.replace s.ids id ci;
  Array.iter (fun l -> s.occurs.(l lsr 1) <- true) c;
  if Array.length c < 2 then begin
    if s.nunits >= Array.length s.units then s.units <- resize s.units (2 * s.nunits + 64) 0;
    s.units.(s.nunits) <- ci;
    s.nunits <- s.nunits + 1
  end else if not (tautology s c) then begin
    (* une tautologie n'est jamais unitaire ni falsifiée : on ne la surveille pas *)
    pick_watch s c 0;
    pick_watch s c 1;
    watch s c.(0) ci c.(1);
    watch s c.(1) ci c.(0);
    if s.value.(c.(1)) < 0 && s.value.(c.(0)) <= 0 then s.pending <- ci :: s.pending
  end

(* ---------- trace ---------- *)

let top_level s = if s.tlen = 0 then 0 else s.level.(s.trail.(s.tlen - 1) lsr 1)

let assign s l lvl r =
  if s.value.(l) = 0 then begin
    let v = l lsr 1 in
    s.value.(l) <- 1;
    s.value.(l lxor 1) <- -1;
    s.level.(v) <- lvl;
    s.reason.(v) <- r;
    s.tpos.(v) <- s.tlen;
    s.phase.(v) <- l land 1;
    s.trail.(s.tlen) <- l;
    s.tlen <- s.tlen + 1
  end

let backjump s lvl =
  while s.tlen > 0 && s.level.(s.trail.(s.tlen - 1) lsr 1) > lvl do
    s.tlen <- s.tlen - 1;
    let l = s.trail.(s.tlen) in
    s.value.(l) <- 0;
    s.value.(l lxor 1) <- 0;
    s.reason.(l lsr 1) <- -1;
    heap_insert s (l lsr 1)
  done;
  if s.qhead >= s.tlen then begin
    s.qhead <- s.tlen;
    s.wpos <- 0
  end

let event s = function
  | Assign (d, lvl, r) ->
    ensure_var s (abs d);
    let r =
      match r with
      | None -> -1
      | Some id -> (match Hashtbl.find_opt s.ids id with Some ci -> ci | None -> -1) in
    assign s (of_dimacs d) lvl r
  | Backjump lvl -> backjump s lvl
  | Learn (id, lits) -> add_clause s id lits
  | Reject ->
    (* par prudence on repropage toute la trace *)
    s.rejects <- s.rejects + 1;
    s.qhead <- 0;
    s.wpos <- 0

(* ---------- propagation ---------- *)

(* Rend l'index d'une clause unitaire ou falsifiée (littéral 0 libre ou faux), -1 au point fixe.
   Reprend en ([qhead], [wpos]) ; aucune allocation hors agrandissement d'une liste. *)
let propagate s =
  let value = s.value in
  let found = ref (-1) in
  while !found < 0 && s.qhead < s.tlen do
    let fl = s.trail.(s.qhead) lxor 1 in
    let ws = s.wdata.(fl) in
    let n = ref s.wlen.(fl) in
    let i = ref s.wpos in
    while !found < 0 && !i < !n do
      let k = 2 * !i in
      if value.(ws.(k + 1)) > 0 then incr i
      else begin
        let ci = ws.(k) in
        let c = s.cls.(ci) in
        if c.(0) = fl then begin
          c.(0) <- c.(1);
          c.(1) <- fl
        end;
        let other = c.(0) in
        ws.(k + 1) <- other;
        if value.(other) > 0 then incr i
        else begin
          let len = Array.length c in
          let j = ref 2 in
          while !j < len && value.(c.(!j)) < 0 do incr j done;
          if !j < len then begin
            (* nouveau surveillé : retrait de cette liste par échange avec la fin *)
            let q = c.(!j) in
            c.(1) <- q;
            c.(!j) <- fl;
            watch s q ci other;
            decr n;
            ws.(k) <- ws.(2 * !n);
            ws.(k + 1) <- ws.(2 * !n + 1)
          end else found := ci
        end
      end
    done;
    s.wlen.(fl) <- !n;
    if !found < 0 then begin
      s.qhead <- s.qhead + 1;
      s.wpos <- 0
    end else s.wpos <- !i
  done;
  !found

(* ---------- analyse de conflit ---------- *)

(* 1-UIP au niveau [lvl] > 0 : (négation de l'UIP, littéraux des niveaux inférieurs).
   [None] si une raison manque. Laisse marqués (date [st]) les variables rencontrées. *)
let first_uip s st ci lvl =
  let others = ref [] and path = ref 0 and idx = ref (s.tlen - 1) in
  let rec resolve c pv =
    for i = 0 to Array.length c - 1 do
      let q = c.(i) in
      let v = q lsr 1 in
      if v <> pv && s.mark.(v) <> st && s.level.(v) > 0 then begin
        s.mark.(v) <- st;
        bump s v;
        if s.level.(v) >= lvl then incr path else others := q :: !others
      end
    done;
    while s.mark.(s.trail.(!idx) lsr 1) <> st do decr idx done;
    let p = s.trail.(!idx) in
    let v = p lsr 1 in
    decr idx;
    decr path;
    if !path <= 0 then Some (p lxor 1, !others)
    else if s.reason.(v) < 0 then None
    else resolve s.cls.(s.reason.(v)) v
  in
  resolve s.cls.(ci) (-1)

(* [q] est redondant si sa raison remonte aux littéraux marqués ou au niveau 0.
   [levels] : masque des niveaux de la clause, pour échouer tôt. *)
let redundant s st levels q =
  let stack = ref [ q lsr 1 ] and added = ref [] and ok = ref true in
  while !ok && !stack <> [] do
    let v = List.hd !stack in
    stack := List.tl !stack;
    let c = s.cls.(s.reason.(v)) in
    let i = ref 0 in
    while !ok && !i < Array.length c do
      let w = c.(!i) lsr 1 in
      if w <> v && s.mark.(w) <> st && s.level.(w) > 0 then begin
        if s.reason.(w) >= 0 && (1 lsl (s.level.(w) land 31)) land levels <> 0 then begin
          s.mark.(w) <- st;
          stack := w :: !stack;
          added := w :: !added
        end else ok := false
      end;
      incr i
    done
  done;
  if not !ok then List.iter (fun w -> s.mark.(w) <- 0) !added;
  !ok

(* Chaîne RUP à partir de la négation de [learnt] : raisons de tous les littéraux utiles
   absents de la clause (niveau 0 compris), dans l'ordre de la trace, puis la clause falsifiée. *)
let hints s ci learnt =
  s.stamp <- s.stamp + 1;
  let st = s.stamp in
  List.iter (fun l -> s.mark.(l lsr 1) <- st) learnt;
  let todo = ref [] and need = ref [] in
  let visit pv c =
    for i = 0 to Array.length c - 1 do
      let v = c.(i) lsr 1 in
      if v <> pv && s.mark.(v) <> st then begin
        s.mark.(v) <- st;
        todo := v :: !todo
      end
    done in
  visit (-1) s.cls.(ci);
  while !todo <> [] do
    let v = List.hd !todo in
    todo := List.tl !todo;
    let r = s.reason.(v) in
    if r >= 0 then begin
      need := s.tpos.(v) :: !need;
      visit v s.cls.(r)
    end
  done;
  let sorted = List.sort (fun (a : int) b -> compare a b) !need in
  let reason_at pos = s.cid.(s.reason.(s.trail.(pos) lsr 1)) in
  List.rev (s.cid.(ci) :: List.rev_map reason_at sorted)

let restart s =
  (* Luby : 1 1 2 1 1 2 4 ... *)
  let rec luby i =
    let k = ref 1 in
    while (1 lsl !k) - 1 < i do incr k done;
    if (1 lsl !k) - 1 = i then 1 lsl (!k - 1) else luby (i - (1 lsl (!k - 1)) + 1) in
  s.restarts <- s.restarts + 1;
  s.since_restart <- 0;
  s.limit <- restart_unit * luby (s.restarts + 1)

(* Au redémarrage, seules les raisons du niveau 0 restent affectées : elles sont gardées. Rend les identifiants
   supprimés et les retire des listes de surveillance. *)
let reduce_db s =
  if not s.deletion || s.nlearnt < s.max_learnt then []
  else begin
    let locked = Array.make s.ncls false in
    for i = 0 to s.tlen - 1 do
      let v = s.trail.(i) lsr 1 in
      if s.level.(v) = 0 && s.reason.(v) >= 0 then locked.(s.reason.(v)) <- true
    done;
    let cand = ref [] in
    for ci = s.ncls - 1 downto 0 do
      if s.lbd.(ci) > 2 && Array.length s.cls.(ci) > 2 && not locked.(ci) then cand := ci :: !cand
    done;
    (* plus grand LBD d'abord, puis les plus anciennes *)
    let cand = List.stable_sort (fun a b -> compare s.lbd.(b) s.lbd.(a)) !cand in
    let rec drop k acc = function
      | ci :: rest when k > 0 ->
        let id = s.cid.(ci) in
        Hashtbl.remove s.ids id;
        s.cls.(ci) <- [||];
        s.lbd.(ci) <- -1;
        drop (k - 1) (id :: acc) rest
      | _ -> acc in
    let ids = drop (List.length cand / 2) [] cand in
    let n = List.length ids in
    s.nlearnt <- s.nlearnt - n;
    s.deleted <- s.deleted + n;
    s.max_learnt <- s.max_learnt + reduce_step;
    for l = 0 to Array.length s.wlen - 1 do
      let w = s.wdata.(l) and m = ref 0 in
      for i = 0 to s.wlen.(l) - 1 do
        let ci = w.(2 * i) in
        if Array.length s.cls.(ci) > 0 then begin
          w.(2 * !m) <- ci;
          w.(2 * !m + 1) <- w.(2 * i + 1);
          incr m
        end
      done;
      s.wlen.(l) <- !m
    done;
    s.wpos <- 0;
    s.pending <- List.filter (fun ci -> Array.length s.cls.(ci) > 0) s.pending;
    ids
  end

let conflict s ci =
  let top = top_level s in
  let lvl = Array.fold_left (fun m l -> max m s.level.(l lsr 1)) 0 s.cls.(ci) in
  if top > 0 && lvl = 0 then begin restart s; Restart [] end  (* falsifiée au niveau 0 : on y redescend d'abord *)
  else begin
    s.conflicts <- s.conflicts + 1;
    s.since_restart <- s.since_restart + 1;
    let id = s.cid.(ci) in
    if top = 0 then Conflict (id, [], hints s ci [], 0)
    else begin
      s.stamp <- s.stamp + 1;
      let st = s.stamp in
      match first_uip s st ci lvl with
      | None -> Conflict (id, [], [], 0)  (* état incohérent : refus, puis repli du noyau *)
      | Some (uip, others) ->
        let levels =
          List.fold_left (fun m q -> m lor (1 lsl (s.level.(q lsr 1) land 31))) 0 others in
        let kept =
          List.filter
            (fun q -> s.reason.(q lsr 1) < 0 || not (redundant s st levels q))
            others in
        (* niveau le plus haut en tête : c'est le niveau de retour *)
        let kept =
          List.stable_sort (fun a b -> compare s.level.(b lsr 1) s.level.(a lsr 1)) kept in
        let bj = match kept with [] -> 0 | q :: _ -> s.level.(q lsr 1) in
        let learnt = uip :: kept in
        s.var_inc <- s.var_inc /. var_decay;
        Conflict (id, List.map to_dimacs learnt, hints s ci learnt, bj)
    end
  end

(* ---------- réponse ---------- *)

let unit_answer s ci l =
  s.propagations <- s.propagations + 1;
  Unit (s.cid.(ci), to_dimacs l)

(* Première clause de 0 ou 1 littéral non satisfaite, -1 sinon. *)
let check_units s =
  let rec go k =
    if k >= s.nunits then -1
    else begin
      let ci = s.units.(k) in
      let c = s.cls.(ci) in
      if Array.length c = 1 && s.value.(c.(0)) > 0 then begin
        if k = s.ucur && s.level.(c.(0) lsr 1) = 0 then s.ucur <- k + 1;
        go (k + 1)
      end else ci
    end in
  go s.ucur

(* Clauses en attente : (index, littéral libre ou -1 si falsifiée) ; les autres sont oubliées. *)
let rec check_pending s =
  match s.pending with
  | [] -> None
  | ci :: rest ->
    let free = ref (-1) and nfree = ref 0 and sat = ref false in
    Array.iter
      (fun l ->
         if s.value.(l) > 0 then sat := true
         else if s.value.(l) = 0 then begin free := l; incr nfree end)
      s.cls.(ci);
    if !sat || !nfree > 1 then begin
      s.pending <- rest;
      check_pending s
    end else Some (ci, !free)

let rec decide s =
  if s.hsize = 0 then Stop
  else begin
    let v = s.heap.(0) in
    if s.value.(2 * v) <> 0 || not s.occurs.(v) then begin
      heap_pop s;
      decide s
    end else begin
      s.decisions <- s.decisions + 1;
      Decide (if s.phase.(v) = 0 then v else - v)
    end
  end

let next s =
  s.started <- true;
  let ci = check_units s in
  if ci >= 0 then begin
    let c = s.cls.(ci) in
    if Array.length c = 1 && s.value.(c.(0)) = 0 then unit_answer s ci c.(0)
    else conflict s ci
  end else
    match check_pending s with
    | Some (ci, l) -> if l >= 0 then unit_answer s ci l else conflict s ci
    | None ->
      let ci = propagate s in
      if ci >= 0 then begin
        let l = s.cls.(ci).(0) in
        if s.value.(l) = 0 then unit_answer s ci l else conflict s ci
      end
      else if s.since_restart >= s.limit && top_level s > 0 then begin
        restart s;
        Restart (reduce_db s)
      end else decide s

let stats s =
  [ "conflicts", s.conflicts;
    "decisions", s.decisions;
    "propagations", s.propagations;
    "restarts", s.restarts;
    "rejects", s.rejects;
    "deleted", s.deleted ]

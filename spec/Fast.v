(** Noyau CDCL à « vérificateur dans la boucle » : un oracle NON FIABLE (littéraux surveillés, heuristiques,
    analyse de conflit, redémarrages) propose chaque pas ; le noyau le valide (affectation et clauses en
    [PositiveMap]) avant de l'appliquer.  Proposition refusée ou [AStop] : un pas de repli vérifié (la boucle de
    [Cdcl]).  Les théorèmes valent pour TOUT oracle :
    - [solve_fast_unsat_sound] : [Unsat p] implique [lrat_check f p = true] ;
    - [solve_fast_sat_sound]   : [Sat v] implique [sat_cnf v f] ;
    - [solve_fast_complete]    : avec un carburant d'au moins [S restarts * cdcl_bound f], jamais [Unknown].
    Le carburant est binaire : aucun [nat] de taille 2^N n'est construit à l'exécution. *)
From Stdlib Require Import ZArith List PArith FMapPositive Bool Lia.
From AizelinSAT Require Import Lrat Dpll Analyze Trace Normalize Cdcl Termination.
Import ListNotations.
Open Scope Z_scope.

(** * Affectation en table *)

Definition lit_key (l : Z) : positive :=
  match l with Z0 => xH | Zpos p => xO p | Zneg p => xI p end.

Lemma lit_key_inj : forall a b, lit_key a = lit_key b -> a = b.
Proof. intros [|a|a] [|b|b] H; cbn in H; congruence. Qed.

Definition amap := M.t unit.
Definition amem (m : amap) (l : Z) : bool :=
  match M.find (lit_key l) m with Some _ => true | None => false end.
Definition aadd (l : Z) (m : amap) : amap := M.add (lit_key l) tt m.
Definition adel (l : Z) (m : amap) : amap := M.remove (lit_key l) m.
Definition aof (a : list Z) : amap := fold_left (fun m l => aadd l m) a (M.empty unit).

(** La table [m] représente l'affectation [a]. *)
Definition agree (m : amap) (a : list Z) : Prop := forall l, amem m l = true <-> In l a.

Lemma amem_empty : forall l, amem (M.empty unit) l = false.
Proof. intros l. unfold amem. rewrite M.gempty. reflexivity. Qed.

Lemma amem_add : forall l m x, amem (aadd l m) x = true <-> l = x \/ amem m x = true.
Proof.
  intros l m x. unfold amem, aadd. destruct (Z.eq_dec x l) as [->|Hne].
  - rewrite M.gss. split; [intros _; left; reflexivity|reflexivity].
  - rewrite M.gso by (intro H; exact (Hne (lit_key_inj _ _ H))).
    split; [intros H; right; exact H|intros [H|H]; [congruence|exact H]].
Qed.

Lemma agree_empty : agree (M.empty unit) [].
Proof. intros l. rewrite amem_empty. split; [discriminate|intros []]. Qed.

Lemma agree_add : forall m a l, agree m a -> agree (aadd l m) (l :: a).
Proof. intros m a l H x. rewrite amem_add, (H x). reflexivity. Qed.

Lemma agree_del : forall m a l, agree m (l :: a) -> ~ In l a -> agree (adel l m) a.
Proof.
  intros m a l H Hn x. unfold amem, adel. destruct (Z.eq_dec x l) as [->|Hne].
  - rewrite M.grs. split; [discriminate|intros Hx; contradiction].
  - rewrite M.gro by (intro E; exact (Hne (lit_key_inj _ _ E))). fold (amem m x). rewrite (H x).
    split; [intros [E|Hx]; [congruence|exact Hx]|intros Hx; right; exact Hx].
Qed.

Lemma agree_aof : forall a, agree (aof a) a.
Proof.
  assert (H : forall a m x, amem (fold_left (fun m l => aadd l m) a m) x = true <-> In x a \/ amem m x = true).
  { induction a as [|l a IH]; intros m x; cbn [fold_left In].
    - split; [intros H; right; exact H|intros [[]|H]; exact H].
    - rewrite IH, amem_add. tauto. }
  intros a x. unfold aof. rewrite H, amem_empty.
  split; [intros [Hx|Hx]; [exact Hx|discriminate]|intros Hx; left; exact Hx].
Qed.

Lemma amem_satisfied : forall m a l, agree m a -> amem m l = satisfied a l.
Proof.
  intros m a l H. apply eq_true_iff_eq. rewrite (H l).
  split; [apply satisfied_true|apply satisfied_in].
Qed.

(** * Vérificateur sur table *)

Fixpoint reduce_fast (m : amap) (c : clause) : option (list Z) :=
  match c with
  | [] => Some []
  | l :: c' =>
      if amem m l then None
      else match reduce_fast m c' with
           | None => None
           | Some r => if negb (l =? 0) && amem m (- l) then Some r else Some (l :: r)
           end
  end.

Lemma reduce_fast_eq : forall m a c, agree m a -> reduce_fast m c = reduce a c.
Proof.
  intros m a c H. induction c as [|l c IH]; [reflexivity|]. cbn [reduce_fast reduce].
  rewrite (amem_satisfied m a l H), (amem_satisfied m a (- l) H), IH. reflexivity.
Qed.

Fixpoint rup_fast (d : db) (m : amap) (hints : list positive) : bool :=
  match hints with
  | [] => false
  | h :: hs =>
      match M.find h d with
      | None => false
      | Some c =>
          match reduce_fast m c with
          | Some [] => true
          | Some [l] => rup_fast d (aadd l m) hs
          | _ => false
          end
      end
  end.

Lemma rup_fast_eq : forall d hs m a, agree m a -> rup_fast d m hs = rup d a hs.
Proof.
  intros d hs. induction hs as [|h hs IH]; intros m a H; [reflexivity|]. cbn [rup_fast rup].
  destruct (M.find h d) as [c|]; [|reflexivity]. rewrite (reduce_fast_eq m a c H).
  destruct (reduce a c) as [[|l [|l2 r]]|]; try reflexivity. apply IH, agree_add, H.
Qed.

Definition add_ok_fast (d : db) (id : positive) (c : clause) (hints : list positive) : bool :=
  nonzero_clause c
  && (match M.find id d with None => true | Some _ => false end)
  && rup_fast d (aof (map Z.opp c)) hints.

Lemma add_ok_fast_eq : forall d id c hs, add_ok_fast d id c hs = add_ok d id c hs.
Proof.
  intros d id c hs. unfold add_ok_fast, add_ok.
  rewrite (rup_fast_eq d hs _ _ (agree_aof (map Z.opp c))). reflexivity.
Qed.

Fixpoint run_fast (d : db) (p : list step) : bool :=
  match p with
  | [] => false
  | Add id c hs :: rest =>
      if add_ok_fast d id c hs then
        match c with [] => true | _ => run_fast (M.add id c d) rest end
      else false
  | Del ids :: rest => run_fast (delete d ids) rest
  end.

Lemma run_fast_eq : forall p d, run_fast d p = run d p.
Proof.
  induction p as [|[id c hs|ids] p IH]; intros d; cbn [run_fast run]; [reflexivity| |apply IH].
  rewrite add_ok_fast_eq. destruct (add_ok d id c hs); [|reflexivity]. destruct c; [reflexivity|apply IH].
Qed.

Definition lrat_check_fast (f : cnf) (p : list step) : bool :=
  run_fast (load f 1%positive (M.empty clause)) p.

Theorem lrat_check_fast_eq : forall f p, lrat_check_fast f p = lrat_check f p.
Proof. intros f p. apply run_fast_eq. Qed.

(** * Validations des propositions *)

Fixpoint scan_fast (m : amap) (fi : indexed) (bc : option Z) : scan_res :=
  match fi with
  | [] => match bc with None => SAll | Some l => SBranch l end
  | (i, c) :: rest =>
      match reduce_fast m c with
      | None => scan_fast m rest bc
      | Some [] => SConflict i
      | Some (l :: r) =>
          match r with
          | [] => SUnit i l
          | _ => scan_fast m rest (upd bc l)
          end
      end
  end.

Lemma scan_fast_eq : forall m a fi bc, agree m a -> scan_fast m fi bc = scan a fi bc.
Proof.
  intros m a fi bc H. revert bc. induction fi as [|[i c] fi IH]; intros bc; [reflexivity|].
  cbn [scan_fast scan]. rewrite (reduce_fast_eq m a c H).
  destruct (reduce a c) as [[|l [|l2 r]]|]; try reflexivity; apply IH.
Qed.

(** Retour arrière de la trace et de la table. *)
Fixpoint backjump_fast (tr : trail) (bj : nat) (m : amap) : trail * amap :=
  match tr with
  | [] => ([], m)
  | e :: t => if Nat.ltb bj (e_lvl e) then backjump_fast t bj (adel (e_lit e) m) else (tr, m)
  end.

Lemma backjump_fast_spec : forall K bj tr m, trail_ok K tr -> agree m (assign tr) ->
  exists m', backjump_fast tr bj m = (backjump tr bj, m') /\ agree m' (assign (backjump tr bj)).
Proof.
  intros K bj tr. induction tr as [|e t IH]; intros m Hok Ha; [exists m; split; [reflexivity|exact Ha]|].
  cbn [backjump_fast backjump]. destruct (Nat.ltb bj (e_lvl e)); [|exists m; split; [reflexivity|exact Ha]].
  destruct Hok as [Ht [[_ [Hn _]] _]]. apply IH; [exact Ht|]. exact (agree_del _ _ _ Ha Hn).
Qed.

Definition free (m : amap) (l : Z) : bool := negb (l =? 0) && negb (amem m l) && negb (amem m (- l)).

Lemma free_okb : forall m a l, agree m a -> free m l = true -> okb a l.
Proof.
  intros m a l H Hf. unfold free in Hf. apply andb_prop in Hf as [Hf H2]. apply andb_prop in Hf as [H0 H1].
  apply negb_true_iff in H0, H1, H2. apply Z.eqb_neq in H0.
  refine (conj H0 (conj _ _)); intros Hin; apply H in Hin; congruence.
Qed.

Fixpoint nodupb (seen : amap) (c : clause) : bool :=
  match c with
  | [] => true
  | l :: c' => negb (amem seen l) && nodupb (aadd l seen) c'
  end.

Lemma nodupb_spec : forall c seen, nodupb seen c = true ->
  NoDup c /\ forall x, In x c -> amem seen x = false.
Proof.
  induction c as [|l c IH]; intros seen H; [split; [constructor|intros x []]|].
  cbn [nodupb] in H. apply andb_prop in H as [Hl H]. apply negb_true_iff in Hl.
  destruct (IH _ H) as [Hnd Hs]. split.
  - constructor; [|exact Hnd]. intros Hin. pose proof (Hs l Hin) as E.
    assert (amem (aadd l seen) l = true) by (apply amem_add; left; reflexivity). congruence.
  - intros x [<-|Hx]; [exact Hl|]. pose proof (Hs x Hx) as E.
    destruct (amem seen x) eqn:Ex; [|reflexivity].
    assert (amem (aadd l seen) x = true) by (apply amem_add; right; exact Ex). congruence.
Qed.

(** Variables de la formule. *)
Definition var_key (l : Z) : positive := Z.to_pos (Z.abs l).
Definition vars_map (f : cnf) : amap :=
  fold_left (fun m c => fold_left (fun m l => M.add (var_key l) tt m) c m) f (M.empty unit).
Definition vmem (vm : amap) (l : Z) : bool :=
  negb (l =? 0) && match M.find (var_key l) vm with Some _ => true | None => false end.

Lemma vars_clause : forall k c m,
  M.find k (fold_left (fun m l => M.add (var_key l) tt m) c m) <> None ->
  (exists x, In x c /\ var_key x = k) \/ M.find k m <> None.
Proof.
  intros k. induction c as [|l c IH]; intros m H; [right; exact H|].
  cbn [fold_left] in H. destruct (IH _ H) as [[x [Hx E]]|Hm].
  - left. exists x. split; [right; exact Hx|exact E].
  - destruct (Pos.eq_dec k (var_key l)) as [->|Hne].
    + left. exists l. split; [left; reflexivity|reflexivity].
    + right. rewrite M.gso in Hm by exact Hne. exact Hm.
Qed.

Lemma vars_cnf : forall k f m,
  M.find k (fold_left (fun m c => fold_left (fun m l => M.add (var_key l) tt m) c m) f m) <> None ->
  (exists c x, In c f /\ In x c /\ var_key x = k) \/ M.find k m <> None.
Proof.
  intros k. induction f as [|c f IH]; intros m H; [right; exact H|].
  cbn [fold_left] in H. destruct (IH _ H) as [[c0 [x [Hc [Hx E]]]]|Hm].
  - left. exists c0, x. split; [right; exact Hc|]. split; assumption.
  - destruct (vars_clause _ _ _ Hm) as [[x [Hx E]]|Hm']; [|right; exact Hm'].
    left. exists c, x. split; [left; reflexivity|]. split; assumption.
Qed.

Lemma vmem_vin : forall f c, forallb nonzero_clause f = true -> forallb (vmem (vars_map f)) c = true ->
  vin (vars f) c.
Proof.
  intros f c Hnz H l Hl. rewrite forallb_forall in H. pose proof (H l Hl) as Hv.
  unfold vmem in Hv. apply andb_prop in Hv as [Hl0 Hv]. apply negb_true_iff, Z.eqb_neq in Hl0.
  assert (Hf : M.find (var_key l) (vars_map f) <> None)
    by (destruct (M.find (var_key l) (vars_map f)); [discriminate|discriminate Hv]).
  destruct (vars_cnf _ _ _ Hf) as [[c0 [x [Hc0 [Hx E]]]]|E].
  - assert (Hx0 : x <> 0).
    { rewrite forallb_forall in Hnz. exact (nonzero_in c0 x (Hnz c0 Hc0) Hx). }
    assert (Habs : Z.abs x = Z.abs l).
    { unfold var_key in E. apply (f_equal Zpos) in E. rewrite !Z2Pos.id in E by lia. exact E. }
    rewrite <- Habs. exact (vin_vars f c0 Hc0 x Hx).
  - rewrite M.gempty in E. contradiction.
Qed.

(** Miroir des clauses de la boucle. *)
Definition kd_of (K : indexed) : db :=
  fold_left (fun m ic => M.add (fst ic) (snd ic) m) K (M.empty clause).

Definition mirror (kd : db) (K : indexed) : Prop := forall i c, M.find i kd = Some c -> In (i, c) K.

Lemma mirror_add : forall kd K i c, mirror kd K -> mirror (M.add i c kd) ((i, c) :: K).
Proof.
  intros kd K i c H j c' Hf. destruct (Pos.eq_dec j i) as [->|Hne].
  - rewrite M.gss in Hf. injection Hf as <-. left. reflexivity.
  - rewrite M.gso in Hf by exact Hne. right. exact (H j c' Hf).
Qed.

Lemma mirror_kd_of : forall K, mirror (kd_of K) K.
Proof.
  intros K.
  assert (H : forall (l : indexed) (m : db) j c,
            M.find j (fold_left (fun m ic => M.add (fst ic) (snd ic) m) l m) = Some c ->
            In (j, c) l \/ M.find j m = Some c).
  { induction l as [|[i ci] l IH]; intros m j c H; [right; exact H|]. cbn [fold_left fst snd] in H.
    destruct (IH _ _ _ H) as [Hin|Hm]; [left; right; exact Hin|].
    destruct (Pos.eq_dec j i) as [->|Hne].
    - rewrite M.gss in Hm. injection Hm as <-. left. left. reflexivity.
    - rewrite M.gso in Hm by exact Hne. right. exact Hm. }
  intros j c Hf. destruct (H K _ j c Hf) as [Hin|He]; [exact Hin|]. rewrite M.gempty in He. discriminate.
Qed.

(** * Interface de l'oracle *)

Inductive answer :=
  | AUnit (i : positive) (l : Z)
  | ADecide (l : Z)
  | AConflict (i : positive) (learnt : clause) (hints : list positive) (bj : nat)
  | ARestart (del : list positive)   (* redémarrage, avec clauses apprises à oublier *)
  | AStop.

Inductive event :=
  | EAssign (l : Z) (lvl : nat) (reason : option positive)
  | EBackjump (lvl : nat)
  | ELearn (id : positive) (c : clause)
  | EReject.

Record oracle (O : Type) := Oracle { o_next : O -> answer * O; o_event : event -> O -> O }.

(** * Noyau *)

Record fstate (O : Type) := FState {
  sK : indexed;          (* clauses de la boucle : formule normalisée et apprises *)
  skd : db;              (* miroir de [sK] *)
  sd : db;               (* base du vérificateur *)
  snid : positive;       (* premier identifiant libre *)
  srp : list step;       (* preuve, à l'envers *)
  str : trail;
  sam : amap;            (* table de [assign str] *)
  srst : nat;            (* redémarrages restants *)
  so : O }.              (* état de l'oracle *)
Arguments FState {O}.
Arguments sK {O}.
Arguments skd {O}.
Arguments sd {O}.
Arguments snid {O}.
Arguments srp {O}.
Arguments str {O}.
Arguments sam {O}.
Arguments srst {O}.
Arguments so {O}.

Inductive fcfg (O : Type) := Running (s : fstate O) | Finished (r : result).
Arguments Running {O}.
Arguments Finished {O}.

(** * Suppression de clauses *)

Definition idset (ids : list positive) : M.t unit :=
  fold_left (fun m i => M.add i tt m) ids (M.empty unit).

(** Identifiants des clauses raisons de la trace. *)
Definition reasons (tr : trail) : M.t unit :=
  fold_left (fun m e => match e_rsn e with Some r => M.add r tt m | None => m end) tr (M.empty unit).

(** Seules des clauses apprises (identifiant [>= n1]) qui ne sont la raison d'aucune affectation. *)
Definition deletable (n1 : positive) (tr : trail) (ids : list positive) : bool :=
  let rs := reasons tr in forallb (fun i => Pos.leb n1 i && negb (M.mem i rs)) ids.

(** Oubli des clauses [ids], noté [Del] dans la preuve. *)
Definition drop_clauses {O : Type} (s : fstate O) (ids : list positive) : fstate O :=
  match ids with
  | [] => s
  | _ =>
      let ds := idset ids in
      FState (filter (fun ic => negb (M.mem (fst ic) ds)) (sK s)) (delete (skd s) ids) (delete (sd s) ids)
        (snid s) (Del ids :: srp s) (str s) (sam s) (srst s) (so s)
  end.

Section Kernel.
Context (O : Type) (orc : oracle O) (f : cnf) (vm : amap) (n1 : positive).

Definition emit (e : event) (o : O) : O := o_event O orc e o.

Definition set_o (s : fstate O) (o : O) : fstate O :=
  FState (sK s) (skd s) (sd s) (snid s) (srp s) (str s) (sam s) (srst s) o.

Definition push (s : fstate O) (l : Z) (lvl : nat) (rsn : option positive) : fstate O :=
  FState (sK s) (skd s) (sd s) (snid s) (srp s) ((l, lvl, rsn) :: str s) (aadd l (sam s)) (srst s)
    (emit (EAssign l lvl rsn) (so s)).

(** Retour au niveau [bj] ; [tr] et [am] viennent de [backjump_fast]. *)
Definition jump (s : fstate O) (tr : trail) (am : amap) (bj rst : nat) : fstate O :=
  FState (sK s) (skd s) (sd s) (snid s) (srp s) tr am rst (emit (EBackjump bj) (so s)).

Definition add_clause (s : fstate O) (c : clause) (hs : list positive) : fstate O :=
  FState ((snid s, c) :: sK s) (M.add (snid s) c (skd s)) (M.add (snid s) c (sd s)) (Pos.succ (snid s))
    (Add (snid s) c hs :: srp s) (str s) (sam s) (srst s) (emit (ELearn (snid s) c) (so s)).

Definition refute_now (s : fstate O) (hs : list positive) : fcfg O :=
  Finished (Unsat (rev_append (srp s) [Add (snid s) [] hs])).

(** Valide une proposition ; [None] : refusée (aucun événement n'est alors émis). *)
Definition try_answer (s : fstate O) (a : answer) : option (fcfg O) :=
  match a with
  | AUnit i l =>
      match M.find i (skd s) with
      | Some cc =>
          match reduce_fast (sam s) cc with
          | Some [u] =>
              if (u =? l) && free (sam s) l then Some (Running (push s l (top_lvl (str s)) (Some i)))
              else None
          | _ => None
          end
      | None => None
      end
  | ADecide l =>
      if free (sam s) l && vmem vm l then Some (Running (push s l (S (top_lvl (str s))) None)) else None
  | AConflict i c hs bj =>
      match M.find i (skd s) with
      | Some cc =>
          match reduce_fast (sam s) cc with
          | Some [] =>
              if Nat.eqb (top_lvl (str s)) 0%nat then
                if add_ok_fast (sd s) (snid s) [] hs then Some (refute_now s hs) else None
              else if Nat.ltb bj (top_lvl (str s)) then
                let (tr1, am1) := backjump_fast (str s) bj (sam s) in
                match reduce_fast am1 c with
                | Some [p] =>
                    if nodupb (M.empty unit) c && nonzero_clause c && forallb (vmem vm) c && free am1 p then
                      if add_ok_fast (sd s) (snid s) c hs then
                        let s1 := jump s tr1 am1 (top_lvl tr1) (srst s) in
                        Some (Running (push (add_clause s1 c hs) p (top_lvl tr1) (Some (snid s))))
                      else None
                    else None
                | _ => None
                end
              else None
          | _ => None
          end
      | None => None
      end
  | ARestart dl =>
      match srst s with
      | S n =>
          let (tr1, am1) := backjump_fast (str s) 0%nat (sam s) in
          if deletable n1 tr1 dl then Some (Running (drop_clauses (jump s tr1 am1 0%nat n) dl)) else None
      | _ => None
      end
  | AStop => None
  end.

(** Pas de repli : la boucle de [Cdcl] ; sur un conflit, la clause apprise est aussitôt propagée. *)
Definition fallback (s : fstate O) : fcfg O :=
  match scan_fast (sam s) (sK s) None with
  | SAll =>
      let am := sam s in
      let v := fun x => amem am x in
      Finished (if forallb (existsb (eval_lit v)) f then Sat v else Unknown)
  | SUnit i l => Running (push s l (top_lvl (str s)) (Some i))
  | SBranch l => Running (push s l (S (top_lvl (str s))) None)
  | SConflict i =>
      match M.find i (sd s) with
      | None => Finished Unknown
      | Some cc =>
          let L := clause_lvl (str s) cc in
          let (tr1, am1) := backjump_fast (str s) L (sam s) in
          if Nat.eqb L 0%nat then
            let hs := level0_hints tr1 ++ [i] in
            if add_ok_fast (sd s) (snid s) [] hs then refute_now s hs else Finished Unknown
          else
            match learn (sd s) tr1 L i with
            | None => Finished Unknown
            | Some (c, hs) =>
                if add_ok_fast (sd s) (snid s) c hs then
                  let bj := bj_level tr1 L c in
                  let (tr2, am2) := backjump_fast tr1 bj am1 in
                  match reduce_fast am2 c with
                  | Some [u] => Running (push (add_clause (jump s tr2 am2 bj (srst s)) c hs) u bj (Some (snid s)))
                  | _ => Finished Unknown
                  end
                else Finished Unknown
            end
      end
  end.

Definition step_fast (s : fstate O) : fcfg O :=
  let (a, o) := o_next O orc (so s) in
  let s1 := set_o s o in
  match try_answer s1 a with
  | Some r => r
  | None => fallback match a with AStop => s1 | _ => set_o s1 (emit EReject o) end
  end.

Definition next (x : fcfg O) : fcfg O :=
  match x with Running s => step_fast s | Finished _ => x end.

Definition finished (x : fcfg O) : bool :=
  match x with Finished _ => true | Running _ => false end.

End Kernel.

(** Au plus [Pos.to_nat q] pas, avec arrêt anticipé, sans construire de [nat]. *)
Fixpoint iter_until {A : Type} (nx : A -> A) (stop : A -> bool) (q : positive) (x : A) : A :=
  match q with
  | xH => nx x
  | xO q' => let y := iter_until nx stop q' x in if stop y then y else iter_until nx stop q' y
  | xI q' =>
      let x1 := nx x in
      if stop x1 then x1
      else let y := iter_until nx stop q' x1 in if stop y then y else iter_until nx stop q' y
  end.

(** Démarrage comme [cdcl_start] ; les clauses initiales sont annoncées à l'oracle. *)
Definition solve_fast (O : Type) (orc : oracle O) (s0 : O) (f : cnf) (restarts : nat) (fuel : positive) : result :=
  if forallb nonzero_clause f then
    match normalize (index f 1%positive) (after f 1%positive) with
    | (K0, steps, nid1) =>
        match exec (load f 1%positive (M.empty clause)) steps with
        | Some d1 =>
            let o1 := fold_left (fun o ic => o_event O orc (ELearn (fst ic) (snd ic)) o) K0 s0 in
            let s := FState K0 (kd_of K0) d1 nid1 (rev_append steps []) [] (M.empty unit) restarts o1 in
            let vm := vars_map f in
            match iter_until (next O orc f vm nid1) (finished O) fuel (Running s) with
            | Finished r => r
            | Running _ => Unknown
            end
        | None => Unknown
        end
    end
  else Unknown.

(** * Itération *)

Fixpoint nsteps {A : Type} (nx : A -> A) (n : nat) (x : A) : A :=
  match n with 0%nat => x | S k => nsteps nx k (nx x) end.

Lemma nsteps_add : forall (A : Type) (nx : A -> A) a b x, nsteps nx (a + b) x = nsteps nx b (nsteps nx a x).
Proof. intros A nx a. induction a as [|a IH]; intros b x; [reflexivity|]. exact (IH b (nx x)). Qed.

Lemma nsteps_fix : forall (A : Type) (nx : A -> A) n x, nx x = x -> nsteps nx n x = x.
Proof. intros A nx n x H. induction n as [|n IH]; [reflexivity|]. cbn [nsteps]. rewrite H. exact IH. Qed.

Lemma iter_until_spec : forall (A : Type) (nx : A -> A) (stop : A -> bool),
  (forall x, stop x = true -> nx x = x) ->
  forall q x, iter_until nx stop q x = nsteps nx (Pos.to_nat q) x.
Proof.
  intros A nx stop Hs.
  assert (Htwice : forall q, (forall x, iter_until nx stop q x = nsteps nx (Pos.to_nat q) x) ->
    forall x, (let y := iter_until nx stop q x in if stop y then y else iter_until nx stop q y)
              = nsteps nx (Pos.to_nat q + Pos.to_nat q) x).
  { intros q IH x. cbv zeta. rewrite nsteps_add, <- (IH x).
    destruct (stop (iter_until nx stop q x)) eqn:E; [|apply IH].
    symmetry. apply nsteps_fix, Hs, E. }
  induction q as [q IH|q IH|]; intros x.
  - rewrite Pos2Nat.inj_xI. replace (2 * Pos.to_nat q)%nat with (Pos.to_nat q + Pos.to_nat q)%nat by lia.
    cbn [nsteps iter_until]. destruct (stop (nx x)) eqn:E.
    + symmetry. apply nsteps_fix, Hs, E.
    + exact (Htwice q IH (nx x)).
  - rewrite Pos2Nat.inj_xO. replace (2 * Pos.to_nat q)%nat with (Pos.to_nat q + Pos.to_nat q)%nat by lia.
    exact (Htwice q IH x).
  - reflexivity.
Qed.

(** * Correction et terminaison *)

Lemma eval_ext : forall (v v' : valuation) l, (forall x, v x = v' x) -> eval_lit v l = eval_lit v' l.
Proof. intros v v' l H. unfold eval_lit. destruct (l >? 0); rewrite H; reflexivity. Qed.

Lemma Inv_top : forall K d nid tr lv, Inv K d nid tr lv -> Inv K d nid tr (top_lvl tr).
Proof.
  intros K d nid tr lv [Hwf [Hinc [Hfr [Hok [Hlo _]]]]].
  refine (conj Hwf (conj Hinc (conj Hfr (conj Hok (conj Hlo _))))).
  intros e He. exact (top_max tr e Hlo He).
Qed.

Lemma vin_backjump : forall V tr bj, vin V (assign tr) -> vin V (assign (backjump tr bj)).
Proof. intros V tr bj H l Hl. apply H. exact (assign_sub _ tr l (backjump_sub tr bj) Hl). Qed.

Lemma TInv_jump : forall V K0 K d nid tr lv bj, TInv V K0 K d nid tr lv ->
  TInv V K0 K d nid (backjump tr bj) (top_lvl (backjump tr bj)).
Proof.
  intros V K0 K d nid tr lv bj [[Hwf [Hinc [Hfr [Hok [Hlo Hle]]]]] [Ht [_ [HK [Hv Hincl]]]]].
  split.
  { apply (Inv_top _ _ _ _ bj).
    exact (conj Hwf (conj Hinc (conj Hfr (conj (backjump_trail_ok K tr bj Hok)
             (conj (backjump_lvl_ok tr bj Hlo) (backjump_le tr bj Hlo)))))). }
  split; [exact (backjump_tight tr bj Ht)|]. split; [reflexivity|]. split; [exact HK|].
  split; [exact (vin_backjump _ _ _ Hv)|exact Hincl].
Qed.

(** Un retour arrière suivi d'une propagation augmente le rang. *)
Lemma jump_rank : forall N tr bj, tight tr -> lvl_ok tr -> (length tr <= N)%nat -> (bj < top_lvl tr)%nat ->
  (rank N tr + 1 <= rank N (backjump tr bj) + 2 ^ (N - length (backjump tr bj)))%nat.
Proof.
  intros N tr bj Ht Hlo Hlen Hbj.
  pose proof (top_le _ _ (backjump_le tr bj Hlo)) as Htop.
  destruct (backjump_split tr bj) as [pre [He Hp]].
  remember (backjump tr bj) as t eqn:Et. clear Et. subst tr.
  apply (rank_jump N pre t bj); [|exact Ht|exact Hlen|exact Htop|exact Hp].
  intros ->. cbn [app] in Hbj. lia.
Qed.

Lemma delete_find : forall ids (d : db) i c,
  M.find i (delete d ids) = Some c -> M.find i d = Some c /\ ~ In i ids.
Proof.
  unfold delete. induction ids as [|j ids IH]; intros d i c H; [split; [exact H|intros []]|].
  cbn [fold_left] in H. destruct (IH _ _ _ H) as [Hf Hn].
  destruct (Pos.eq_dec i j) as [->|Hne]; [rewrite M.grs in Hf; discriminate|].
  rewrite M.gro in Hf by exact Hne. split; [exact Hf|]. intros [E|E]; [congruence|contradiction].
Qed.

Lemma delete_keep : forall ids (d : db) i, ~ In i ids -> M.find i (delete d ids) = M.find i d.
Proof.
  unfold delete. induction ids as [|j ids IH]; intros d i H; [reflexivity|].
  cbn [fold_left]. rewrite IH by (intro E; apply H; right; exact E).
  apply M.gro. intros ->. apply H. left. reflexivity.
Qed.

Lemma mem_find : forall i (m : M.t unit), M.mem i m = match M.find i m with Some _ => true | None => false end.
Proof. induction i; destruct m; cbn; auto. Qed.

Lemma mem_add : forall (m : M.t unit) j k, M.mem k (M.add j tt m) = true <-> j = k \/ M.mem k m = true.
Proof.
  intros m j k. rewrite !mem_find. destruct (Pos.eq_dec k j) as [->|Hne].
  - rewrite M.gss. split; auto.
  - rewrite M.gso by exact Hne. split; [auto|intros [E|E]; [congruence|exact E]].
Qed.

Lemma idset_mem : forall ids i, M.mem i (idset ids) = true <-> In i ids.
Proof.
  intros ids i. unfold idset.
  assert (G : forall l m, M.mem i (fold_left (fun m i => M.add i tt m) l m) = true <->
                          In i l \/ M.mem i m = true).
  { induction l as [|j l IH]; intros m; cbn [fold_left In]; [tauto|]. rewrite IH, mem_add. tauto. }
  rewrite G, mem_find, M.gempty. split; [intros [H|H]; [exact H|discriminate]|auto].
Qed.

Lemma reasons_mem : forall tr e r, In e tr -> e_rsn e = Some r -> M.mem r (reasons tr) = true.
Proof.
  intros tr e r Hin He. unfold reasons.
  set (g := fun (m : M.t unit) (e0 : entry) => match e_rsn e0 with Some r0 => M.add r0 tt m | None => m end).
  assert (Hmono : forall l m, M.mem r m = true -> M.mem r (fold_left g l m) = true).
  { induction l as [|x l IH]; intros m H; [exact H|]. cbn [fold_left]. apply IH. unfold g.
    destruct (e_rsn x); [apply mem_add; right|]; exact H. }
  generalize (M.empty unit). induction tr as [|x tr IH]; intros m; [destruct Hin|].
  cbn [fold_left]. destruct Hin as [->|Hin]; [|exact (IH Hin _)].
  apply Hmono. unfold g. rewrite He. apply mem_add. left. reflexivity.
Qed.

Lemma trail_ok_keep : forall K K' tr, trail_ok K tr ->
  (forall e i c, In e tr -> e_rsn e = Some i -> In (i, c) K -> In (i, c) K') -> trail_ok K' tr.
Proof.
  intros K K'. induction tr as [|e t IH]; intros H Hk; [exact I|].
  destruct H as [Ht [Hokb Hr]]. split; [|split; [exact Hokb|]].
  - apply IH; [exact Ht|]. intros e' i c He'. exact (Hk e' i c (or_intror He')).
  - intros i Hi. destruct (Hr i Hi) as [c [Hc Hred]]. exists c. split; [|exact Hred].
    exact (Hk e i c (or_introl eq_refl) Hi Hc).
Qed.

Section Proofs.
Context (O : Type) (orc : oracle O) (f : cnf) (R : nat).
Context (n1 : positive).
Context (Hnz : forallb nonzero_clause f = true).
Context (K0 : indexed).
Context (HK0 : forall v, (forall ic, In ic K0 -> sat_clause v (snd ic)) -> sat_cnf v f).
Context (HK0n : forall i c, In (i, c) K0 -> (i < n1)%positive).

Record FInv (s : fstate O) : Prop := mkFInv {
  fi_T : TInv (vars f) K0 (sK s) (sd s) (snid s) (str s) (top_lvl (str s));
  fi_kd : mirror (skd s) (sK s);
  fi_am : agree (sam s) (assign (str s));
  fi_ex : exec (load f 1%positive (M.empty clause)) (rev (srp s)) = Some (sd s);
  fi_rst : (srst s <= R)%nat }.

(** Potentiel : redémarrages consommés, puis rang de la trace. *)
Definition pot (s : fstate O) : nat :=
  ((R - srst s) * 2 ^ S (length (vars f)) + rank (length (vars f)) (str s))%nat.

Definition ok_res (r : result) : Prop :=
  match r with Unsat p => lrat_check f p = true | Sat v => sat_cnf v f | Unknown => False end.

Definition good (n : nat) (x : fcfg O) : Prop :=
  match x with
  | Running s => FInv s /\ (n <= pot s)%nat
  | Finished r => ok_res r
  end.

Lemma good_le : forall m n x, (m <= n)%nat -> good n x -> good m x.
Proof. intros m n [s|r] Hle H; [|exact H]. destruct H as [HI Hp]. split; [exact HI|lia]. Qed.

Lemma FInv_o : forall s o, FInv s -> FInv (set_o O s o).
Proof. intros s o [H1 H2 H3 H4 H5]. constructor; assumption. Qed.

Lemma push_unit : forall s i cc l, FInv s -> In (i, cc) (sK s) ->
  reduce (assign (str s)) cc = Some [l] -> okb (assign (str s)) l ->
  good (S (pot s)) (Running (push O orc s l (top_lvl (str s)) (Some i))).
Proof.
  intros s i cc l [HT Hkd Ham Hex Hr] Hin Hred Hokb. split.
  - constructor; cbn [push sK skd sd snid srp str sam srst].
    + exact (tinv_unit _ _ _ _ _ _ _ _ _ _ HT Hin Hred Hokb).
    + exact Hkd.
    + exact (agree_add _ _ l Ham).
    + exact Hex.
    + exact Hr.
  - unfold pot. cbn [push str srst rank e_rsn snd].
    pose proof (pow2_pos (length (vars f) - length (str s))). lia.
Qed.

Lemma push_branch : forall s l, FInv s -> okb (assign (str s)) l -> In (Z.abs l) (vars f) ->
  good (S (pot s)) (Running (push O orc s l (S (top_lvl (str s))) None)).
Proof.
  intros s l [HT Hkd Ham Hex Hr] Hokb Hl. split.
  - constructor; cbn [push sK skd sd snid srp str sam srst].
    + exact (tinv_branch _ _ _ _ _ _ _ _ HT Hokb Hl).
    + exact Hkd.
    + exact (agree_add _ _ l Ham).
    + exact Hex.
    + exact Hr.
  - unfold pot. cbn [push str srst rank e_rsn snd]. lia.
Qed.

Lemma learnt_step : forall s c hs p tr' am' lv bj, FInv s ->
  TInv (vars f) K0 ((snid s, c) :: sK s) (M.add (snid s) c (sd s)) (Pos.succ (snid s))
    ((p, lv, Some (snid s)) :: tr') lv ->
  agree am' (assign tr') -> add_ok (sd s) (snid s) c hs = true ->
  (rank (length (vars f)) (str s) + 1 <= rank (length (vars f)) ((p, lv, Some (snid s)) :: tr'))%nat ->
  good (S (pot s))
    (Running (push O orc (add_clause O orc (jump O orc s tr' am' bj (srst s)) c hs) p lv (Some (snid s)))).
Proof.
  intros s c hs p tr' am' lv bj [HT Hkd Ham Hex Hr] HT' Ham' Hok Hrk. split.
  - constructor; cbn [push add_clause jump sK skd sd snid srp str sam srst].
    + exact HT'.
    + apply mirror_add. exact Hkd.
    + exact (agree_add _ _ p Ham').
    + cbn [rev]. rewrite exec_app, Hex. cbn [exec]. rewrite Hok. reflexivity.
    + exact Hr.
  - unfold pot. cbn [push add_clause jump str srst]. lia.
Qed.

Lemma refute_good : forall s hs n, FInv s -> add_ok (sd s) (snid s) [] hs = true -> good n (refute_now O s hs).
Proof.
  intros s hs n [_ _ _ Hex _] Hok. cbn [refute_now good ok_res]. unfold lrat_check. rewrite rev_append_rev.
  apply (run_exec _ _ (sd s)); [exact Hex|]. cbn [run]. rewrite Hok. reflexivity.
Qed.

(** La suppression garde l'invariant et le potentiel. *)
Lemma drop_good : forall s ids, FInv s -> deletable n1 (str s) ids = true ->
  FInv (drop_clauses s ids) /\ pot (drop_clauses s ids) = pot s.
Proof.
  intros s ids HI Hd. destruct ids as [|i0 r0] eqn:Ei; [split; [exact HI|reflexivity]|].
  rewrite <- Ei in *.
  assert (Edrop : drop_clauses s ids =
    FState (filter (fun ic => negb (M.mem (fst ic) (idset ids))) (sK s)) (delete (skd s) ids)
      (delete (sd s) ids) (snid s) (Del ids :: srp s) (str s) (sam s) (srst s) (so s))
    by (rewrite Ei; reflexivity).
  rewrite Edrop. split; [|reflexivity].
  destruct HI as [HT Hkd Ham Hex Hr].
  destruct HT as [[Hwf [Hinc [Hfr [Hok [Hlo Hle]]]]] [Ht [_ [HK [Hv Hincl]]]]].
  unfold deletable in Hd. rewrite forallb_forall in Hd.
  set (K' := filter (fun ic => negb (M.mem (fst ic) (idset ids))) (sK s)).
  assert (HK' : forall i c, In (i, c) K' <-> In (i, c) (sK s) /\ ~ In i ids).
  { intros i c. unfold K'. rewrite filter_In. cbn [fst]. rewrite negb_true_iff, <- not_true_iff_false, idset_mem.
    reflexivity. }
  constructor; cbn [sK skd sd snid srp str sam srst].
  - split.
    { refine (conj _ (conj _ (conj _ (conj _ (conj Hlo Hle))))).
      - intros i c H. apply HK' in H. exact (Hwf i c (proj1 H)).
      - intros i c H. apply HK' in H. destruct H as [H Hn]. rewrite delete_keep by exact Hn. exact (Hinc i c H).
      - intros i c H. apply delete_find in H. exact (Hfr i c (proj1 H)).
      - apply (trail_ok_keep (sK s)); [exact Hok|]. intros e i c He Hrs Hin. apply HK'. split; [exact Hin|].
        intros Hi. apply Hd in Hi. apply andb_prop in Hi as [_ Hi].
        rewrite (reasons_mem _ _ _ He Hrs) in Hi. discriminate. }
    split; [exact Ht|]. split; [reflexivity|]. split.
    + intros i c H. apply HK' in H. exact (HK i c (proj1 H)).
    + split; [exact Hv|]. intros [i c] H. apply HK'. split; [exact (Hincl _ H)|].
      intros Hi. apply Hd in Hi. apply andb_prop in Hi as [Hi _]. apply Pos.leb_le in Hi.
      pose proof (HK0n i c H). lia.
  - intros i c H. apply delete_find in H. destruct H as [H Hn]. apply HK'. split; [exact (Hkd i c H)|exact Hn].
  - exact Ham.
  - cbn [rev]. rewrite exec_app, Hex. reflexivity.
  - exact Hr.
Qed.

Lemma try_good : forall s a x, FInv s -> try_answer O orc (vars_map f) n1 s a = Some x -> good (S (pot s)) x.
Proof.
  intros s a x HI H. pose proof HI as [HT Hkd Ham Hex Hr].
  pose proof HT as [[Hwf [Hinc [Hfr [Hok [Hlo Hle]]]]] [Ht [_ [HK [Hv Hincl]]]]].
  destruct a as [i l|l|i c hs bj|dl|]; cbn [try_answer] in H.
  - destruct (M.find i (skd s)) as [cc|] eqn:Ec; [|discriminate].
    rewrite (reduce_fast_eq _ _ cc Ham) in H.
    destruct (reduce (assign (str s)) cc) as [[|u [|u' r]]|] eqn:Er; try discriminate.
    destruct ((u =? l) && free (sam s) l) eqn:Eb; [|discriminate]. injection H as <-.
    apply andb_prop in Eb as [Eu Ef]. apply Z.eqb_eq in Eu. subst u.
    exact (push_unit s i cc l HI (Hkd i cc Ec) Er (free_okb _ _ _ Ham Ef)).
  - destruct (free (sam s) l && vmem (vars_map f) l) eqn:Eb; [|discriminate]. injection H as <-.
    apply andb_prop in Eb as [Ef Evm].
    apply push_branch; [exact HI|exact (free_okb _ _ _ Ham Ef)|].
    assert (Hall : forallb (vmem (vars_map f)) [l] = true) by (cbn [forallb]; rewrite Evm; reflexivity).
    exact (vmem_vin f [l] Hnz Hall l (or_introl eq_refl)).
  - destruct (M.find i (skd s)) as [cc|] eqn:Ec; [|discriminate].
    rewrite (reduce_fast_eq _ _ cc Ham) in H.
    destruct (reduce (assign (str s)) cc) as [[|u r]|]; try discriminate.
    destruct (Nat.eqb (top_lvl (str s)) 0%nat).
    + destruct (add_ok_fast (sd s) (snid s) [] hs) eqn:Ea; [|discriminate]. injection H as <-.
      rewrite add_ok_fast_eq in Ea. exact (refute_good s hs _ HI Ea).
    + destruct (Nat.ltb bj (top_lvl (str s))) eqn:Eb; [|discriminate]. apply Nat.ltb_lt in Eb.
      destruct (backjump_fast_spec (sK s) bj (str s) (sam s) Hok Ham) as [am1 [Ebj Ham1]].
      rewrite Ebj in H. rewrite (reduce_fast_eq _ _ c Ham1) in H.
      destruct (reduce (assign (backjump (str s) bj)) c) as [[|p [|p' r']]|] eqn:Er; try discriminate.
      destruct (nodupb (M.empty unit) c && nonzero_clause c && forallb (vmem (vars_map f)) c && free am1 p)
        eqn:Ecs; [|discriminate].
      destruct (add_ok_fast (sd s) (snid s) c hs) eqn:Ea; [|discriminate]. injection H as <-.
      rewrite add_ok_fast_eq in Ea.
      apply andb_prop in Ecs as [Ecs Efree]. apply andb_prop in Ecs as [Ecs Evm].
      apply andb_prop in Ecs as [Hdup Hzero].
      destruct (nodupb_spec _ _ Hdup) as [Hndc _].
      pose proof (fun l => nonzero_in c l Hzero) as Hnzc.
      pose proof (inv_learn (sK s) (sd s) (snid s) (str s) c bj Hwf Hinc Hfr Hok Hlo Hnzc Hndc) as HI'.
      assert (HT' : TInv (vars f) K0 ((snid s, c) :: sK s) (M.add (snid s) c (sd s)) (Pos.succ (snid s))
                      (backjump (str s) bj) (top_lvl (backjump (str s) bj))).
      { split; [exact (Inv_top _ _ _ _ _ HI')|]. split; [exact (backjump_tight _ _ Ht)|].
        split; [reflexivity|]. split.
        - intros i0 c0 [E|Hin]; [injection E as <- <-; exact (vmem_vin f c Hnz Evm)|exact (HK i0 c0 Hin)].
        - split; [exact (vin_backjump _ _ _ Hv)|]. intros y Hy. right. exact (Hincl y Hy). }
      apply learnt_step; [exact HI| |exact Ham1|exact Ea|].
      * exact (tinv_unit _ _ _ _ _ _ _ _ _ _ HT' (or_introl eq_refl) Er (free_okb _ _ _ Ham1 Efree)).
      * cbn [rank e_rsn snd]. exact (jump_rank _ _ bj Ht Hlo (trail_length _ _ _ Hok Hv) Eb).
  - destruct (srst s) as [|n] eqn:En; [discriminate|].
    destruct (backjump_fast_spec (sK s) 0%nat (str s) (sam s) Hok Ham) as [am1 [Ebj Ham1]].
    rewrite Ebj in H.
    destruct (deletable n1 (backjump (str s) 0%nat) dl) eqn:Ed; [|discriminate]. injection H as <-.
    set (s0 := jump O orc s (backjump (str s) 0%nat) am1 0%nat n).
    assert (HI0 : FInv s0).
    { constructor; cbn [s0 jump sK skd sd snid srp str sam srst];
        [exact (TInv_jump _ _ _ _ _ _ _ 0%nat HT)|exact Hkd|exact Ham1|exact Hex|lia]. }
    destruct (drop_good s0 dl HI0 Ed) as [HI' Hp']. split; [exact HI'|]. rewrite Hp'.
    unfold pot. cbn [s0 jump str srst]. rewrite En.
      pose proof (rank_max (length (vars f)) (str s) (trail_length _ _ _ Hok Hv)) as Hmax.
      replace (R - n)%nat with (S (R - S n))%nat by lia. cbn [Nat.mul].
      set (P := (2 ^ S (length (vars f)))%nat) in *. lia.
  - discriminate.
Qed.

Lemma fallback_good : forall s, FInv s -> good (S (pot s)) (fallback O orc f s).
Proof.
  intros s HI. pose proof HI as [HT Hkd Ham Hex Hr].
  pose proof HT as [[Hwf [Hinc [Hfr [Hok [Hlo Hle]]]]] [Ht [_ [HK [Hv Hincl]]]]].
  assert (Hwfi : wf_fi (sK s)) by (intros i c l Hin Hl; exact (proj1 (Hwf i c Hin) l Hl)).
  pose proof (scan_spec (sK s) (assign (str s)) None Hwfi (fun l0 H => ltac:(discriminate))) as Hs.
  unfold fallback. rewrite (scan_fast_eq _ _ _ _ Ham).
  destruct (scan (assign (str s)) (sK s) None) as [i|i l|l|] eqn:Es.
  - destruct Hs as [cc [Hin Hred]]. rewrite (Hinc i cc Hin).
    destruct (Hwf i cc Hin) as [Hnz0 Hnd0].
    destruct (conflict_prep (sK s) (str s) cc Hok Hlo Hred Hnz0 _ eq_refl) as [Hred1 _].
    cbv zeta.
    destruct (backjump_fast_spec (sK s) (clause_lvl (str s) cc) (str s) (sam s) Hok Ham) as [am1 [Ebj Ham1]].
    rewrite Ebj.
    pose proof (backjump_trail_ok _ _ (clause_lvl (str s) cc) Hok) as Hok1.
    destruct (Nat.eqb (clause_lvl (str s) cc) 0%nat) eqn:EL.
    + apply Nat.eqb_eq in EL.
      assert (Hadd : add_ok (sd s) (snid s) []
                (level0_hints (backjump (str s) (clause_lvl (str s) cc)) ++ [i]) = true).
      { apply add_ok_intro; [reflexivity|exact (fresh_none _ _ Hfr)|]. cbn [map].
        refine (rup_chain_end _ (sd s) [] (assign (backjump (str s) (clause_lvl (str s) cc))) i cc _
                  (Hinc i cc Hin) Hred1).
        apply (chain_level0 (sK s) (sd s) _ Hinc Hok1).
        intros e He Hre. pose proof (backjump_le (str s) _ Hlo e He) as H1.
        pose proof (lvl_ok_rsn _ e (backjump_lvl_ok _ _ Hlo) He Hre). lia. }
      rewrite add_ok_fast_eq, Hadd. exact (refute_good s _ _ HI Hadd).
    + apply Nat.eqb_neq in EL.
      destruct (tinv_learn (vars f) K0 (sK s) (sd s) (snid s) (str s) (top_lvl (str s)) i cc HT Hin Hred EL)
        as [c [hs [u [Hl [Hadd [Hscan [HT' Hrk]]]]]]].
      rewrite Hl, add_ok_fast_eq, Hadd.
      set (tr1 := backjump (str s) (clause_lvl (str s) cc)) in *.
      set (bj := bj_level tr1 (clause_lvl (str s) cc) c) in *.
      destruct (backjump_fast_spec (sK s) bj tr1 am1 Hok1 Ham1) as [am2 [Ebj2 Ham2]].
      rewrite Ebj2.
      assert (Hred2 : reduce (assign (backjump tr1 bj)) c = Some [u]).
      { pose proof HT' as [[Hwf' [Hinc' _]] _].
        assert (Hwfi' : wf_fi ((snid s, c) :: sK s))
          by (intros j c' l Hj Hl'; exact (proj1 (Hwf' j c' Hj) l Hl')).
        pose proof (scan_spec _ (assign (backjump tr1 bj)) None Hwfi' (fun l0 H => ltac:(discriminate))) as Hs2.
        rewrite Hscan in Hs2. destruct Hs2 as [c' [Hin' [Hr' _]]].
        pose proof (Hinc' _ _ Hin') as E. rewrite M.gss in E. injection E as E'. rewrite E'. exact Hr'. }
      rewrite (reduce_fast_eq _ _ c Ham2), Hred2.
      exact (learnt_step s c hs u (backjump tr1 bj) am2 bj bj HI HT' Ham2 Hadd Hrk).
  - destruct Hs as [cc [Hin [Hred Hokb]]]. exact (push_unit s i cc l HI Hin Hred Hokb).
  - apply push_branch; [exact HI|exact Hs|].
    destruct (scan_branch_in _ _ _ _ Es) as [Hb|[i [c [Hin Hl]]]]; [discriminate|]. exact (HK i c Hin l Hl).
  - cbv zeta.
    assert (Hm : forallb (existsb (eval_lit (fun x => amem (sam s) x))) f = true).
    { apply forallb_forall. intros c Hc. apply sat_clause_iff. refine (HK0 _ _ c Hc).
      intros [i c0] Hin. destruct (reduce_none _ _ (proj2 Hs i c0 (Hincl _ Hin))) as [l [Hl Hla]].
      exists l. split; [exact Hl|].
      rewrite (eval_ext _ (val_of (assign (str s)))).
      - exact (model_lit _ _ (trail_ok_cons_ _ _ Hok) Hla).
      - intros x. exact (amem_satisfied _ _ x Ham). }
    rewrite Hm. cbn [good ok_res]. intros c Hc. apply sat_clause_iff.
    rewrite forallb_forall in Hm. exact (Hm c Hc).
Qed.

(** Un pas depuis un état correct : réponse correcte, ou état correct de potentiel strictement plus grand. *)
Lemma step_good : forall s, FInv s -> good (S (pot s)) (step_fast O orc f (vars_map f) n1 s).
Proof.
  intros s HI. unfold step_fast. destruct (o_next O orc (so s)) as [a o].
  pose proof (FInv_o s o HI) as HI1. cbv zeta.
  destruct (try_answer O orc (vars_map f) n1 (set_o O s o) a) as [x|] eqn:E.
  - exact (try_good _ a x HI1 E).
  - destruct a; first [exact (fallback_good _ HI1) | exact (fallback_good _ (FInv_o _ _ HI1))].
Qed.

Lemma run_good : forall n s, FInv s ->
  good (pot s + n) (nsteps (next O orc f (vars_map f) n1) n (Running s)).
Proof.
  induction n as [|n IH]; intros s HI.
  - split; [exact HI|lia].
  - cbn [nsteps next]. pose proof (step_good s HI) as H.
    destruct (step_fast O orc f (vars_map f) n1 s) as [s'|r].
    + destruct H as [HI' Hp]. apply (good_le _ (pot s' + n)); [lia|exact (IH s' HI')].
    + rewrite nsteps_fix by reflexivity. exact H.
Qed.

Lemma pot_bound : forall s, FInv s -> (pot s < S R * 2 ^ S (length (vars f)))%nat.
Proof.
  intros s [HT _ _ _ Hr].
  pose proof HT as [[_ [_ [_ [Hok _]]]] [_ [_ [_ [Hv _]]]]].
  pose proof (rank_max (length (vars f)) (str s) (trail_length _ _ _ Hok Hv)) as Hmax.
  unfold pot. set (P := (2 ^ S (length (vars f)))%nat) in *.
  assert (((R - srst s) * P <= R * P)%nat) by (apply Nat.mul_le_mono_r; lia).
  cbn [Nat.mul]. lia.
Qed.

End Proofs.

(** * Théorèmes principaux *)

Lemma solve_fast_master : forall (O : Type) (orc : oracle O) s0 f R fuel,
  forallb nonzero_clause f = true ->
  match solve_fast O orc s0 f R fuel with
  | Unsat p => lrat_check f p = true
  | Sat v => sat_cnf v f
  | Unknown => (Pos.to_nat fuel < S R * cdcl_bound f)%nat
  end.
Proof.
  intros O orc s0 f R fuel Hnz. unfold solve_fast. rewrite Hnz.
  destruct (normalize (index f 1%positive) (after f 1%positive)) as [[K0 st] n] eqn:En.
  pose proof (wf_fi_index f 1%positive Hnz) as Hwfi.
  assert (Hfr0 : fresh (M.empty clause) 1%positive) by (intros i c H; rewrite M.gempty in H; discriminate).
  destruct (normalize_spec (index f 1%positive) (after f 1%positive) (load f 1%positive (M.empty clause))
              Hwfi (fun i c H => index_inc f 1%positive _ i c H)
              (load_fresh f 1%positive _ Hfr0) K0 st n En)
    as [d1 [He [_ [Hi [Hf [Hw _]]]]]].
  rewrite He. cbv zeta.
  set (o1 := fold_left _ K0 s0).
  set (s := FState K0 (kd_of K0) d1 n (rev_append st []) [] (M.empty unit) R o1).
  rewrite iter_until_spec by (intros [s'|r] Hfin; [discriminate|reflexivity]).
  assert (HI : FInv O f R K0 s).
  { constructor; cbn [s sK skd sd snid srp str sam srst].
    - split; [exact (conj Hw (conj Hi (conj Hf (conj I (conj I (fun e H => False_ind _ H))))))|].
      split; [exact I|]. split; [reflexivity|]. split.
      + intros i c Hin. destruct (normalize_sub _ _ _ _ _ En i c Hin) as [j [c0 [Hj Hincl]]].
        intros l Hl. exact (vin_vars f c0 (index_in _ _ _ _ Hj) l (Hincl l Hl)).
      + split; [intros l []|apply incl_refl].
    - apply mirror_kd_of.
    - exact agree_empty.
    - rewrite rev_append_rev, app_nil_r, rev_involutive. exact He.
    - apply Nat.le_refl. }
  assert (HK0 : forall v, (forall ic, In ic K0 -> sat_clause v (snd ic)) -> sat_cnf v f).
  { intros v Hsat c Hc. destruct (index_of f 1%positive c Hc) as [j Hj].
    exact (proj1 (normalize_sat _ _ Hwfi K0 st n En v) Hsat (j, c) Hj). }
  assert (HK0n : forall i c, In (i, c) K0 -> (i < n)%positive).
  { intros i c Hin. exact (Hf i c (Hi i c Hin)). }
  assert (Hp0 : pot O f R s = 0%nat) by (unfold pot; cbn [s str srst rank]; rewrite Nat.sub_diag; reflexivity).
  pose proof (run_good O orc f R n Hnz K0 HK0 HK0n (Pos.to_nat fuel) s HI) as H.
  destruct (nsteps (next O orc f (vars_map f) n) (Pos.to_nat fuel) (Running s)) as [s'|r].
  - destruct H as [HI' Hp]. pose proof (pot_bound O f R K0 s' HI') as Hb.
    unfold cdcl_bound. replace (length (vars f) + 2)%nat with (S (S (length (vars f)))) by lia.
    rewrite (Nat.pow_succ_r' 2 (S (length (vars f)))).
    set (P := (2 ^ S (length (vars f)))%nat) in *. nia.
  - cbn [good ok_res] in H. destruct r; [exact H|exact H|contradiction].
Qed.

Theorem solve_fast_unsat_sound : forall (O : Type) (orc : oracle O) s0 f R fuel p,
  solve_fast O orc s0 f R fuel = Unsat p -> lrat_check f p = true.
Proof.
  intros O orc s0 f R fuel p H.
  destruct (forallb nonzero_clause f) eqn:Hnz; [|unfold solve_fast in H; rewrite Hnz in H; discriminate].
  pose proof (solve_fast_master O orc s0 f R fuel Hnz) as Hm. rewrite H in Hm. exact Hm.
Qed.

Theorem solve_fast_sat_sound : forall (O : Type) (orc : oracle O) s0 f R fuel v,
  solve_fast O orc s0 f R fuel = Sat v -> sat_cnf v f.
Proof.
  intros O orc s0 f R fuel v H.
  destruct (forallb nonzero_clause f) eqn:Hnz; [|unfold solve_fast in H; rewrite Hnz in H; discriminate].
  pose proof (solve_fast_master O orc s0 f R fuel Hnz) as Hm. rewrite H in Hm. exact Hm.
Qed.

Theorem solve_fast_complete : forall (O : Type) (orc : oracle O) s0 f R fuel,
  forallb nonzero_clause f = true -> (S R * cdcl_bound f <= Pos.to_nat fuel)%nat ->
  solve_fast O orc s0 f R fuel <> Unknown.
Proof.
  intros O orc s0 f R fuel Hnz Hfuel H.
  pose proof (solve_fast_master O orc s0 f R fuel Hnz) as Hm. rewrite H in Hm. lia.
Qed.

Print Assumptions solve_fast_unsat_sound.
Print Assumptions solve_fast_sat_sound.
Print Assumptions solve_fast_complete.
Print Assumptions lrat_check_fast_eq.

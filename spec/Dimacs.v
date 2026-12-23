(** Entrées texte : DIMACS (CNF) et LRAT (fragment RUP, ajouts et suppressions) vers [cnf] et [list step],
    puis vérification de bout en bout sur des chaînes. CR et LF terminent une ligne. Les lignes commençant par
    [c] sont des commentaires. Une CNF a exactement une ligne « p cnf N M », avant les clauses, et M clauses
    (une variable au-delà de N est acceptée) ; la fin « % » / « 0 » des CNF SATLIB est ignorée. En LRAT, les
    lignes commençant par [p] sont aussi ignorées. *)
From Stdlib Require Import ZArith List PArith Bool Ascii String.
From AizelinSAT Require Import Lrat.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

(** * Analyse lexicale *)

Inductive tok := TInt (z : Z) | TD.

Fixpoint explode (s : string) : list ascii :=
  match s with EmptyString => [] | String c s' => c :: explode s' end.

Definition is_nl (c : ascii) : bool := Ascii.eqb c "010"%char || Ascii.eqb c "013"%char.
Definition is_space (c : ascii) : bool := Ascii.eqb c " "%char || Ascii.eqb c "009"%char.

Fixpoint split_on (p : ascii -> bool) (cs : list ascii) : list (list ascii) :=
  match cs with
  | [] => [[]]
  | c :: cs' =>
      let r := split_on p cs' in
      if p c then [] :: r
      else match r with w :: ws => (c :: w) :: ws | [] => [[c]] end
  end.

Definition is_digit (c : ascii) : bool :=
  let n := nat_of_ascii c in (Nat.leb 48 n) && (Nat.leb n 57).

Definition digit_val (c : ascii) : Z := Z.of_nat (nat_of_ascii c) - 48.

Definition nat_of_digits (ds : list ascii) : Z :=
  fold_left (fun a c => a * 10 + digit_val c) ds 0.

Definition lex_word (w : list ascii) : option tok :=
  match w with
  | cons "d"%char nil => Some TD
  | cons "-"%char ds =>
      if negb (Nat.eqb (List.length ds) 0) && forallb is_digit ds then Some (TInt (- nat_of_digits ds))
      else None
  | ds => if forallb is_digit ds then Some (TInt (nat_of_digits ds)) else None
  end.

Fixpoint lex_words (ws : list (list ascii)) : option (list tok) :=
  match ws with
  | [] => Some []
  | [] :: ws' => lex_words ws'
  | w :: ws' =>
      match lex_word w, lex_words ws' with
      | Some t, Some ts => Some (t :: ts)
      | _, _ => None
      end
  end.

Definition is_comment_line (l : list ascii) : bool :=
  match l with
  | c :: _ => Ascii.eqb c "c"%char || Ascii.eqb c "p"%char
  | [] => false
  end.

Fixpoint lex_lines (ls : list (list ascii)) : option (list tok) :=
  match ls with
  | [] => Some []
  | l :: ls' =>
      if is_comment_line l then lex_lines ls'
      else match lex_words (split_on is_space l), lex_lines ls' with
           | Some ts, Some ts' => Some (ts ++ ts')
           | _, _ => None
           end
  end.

Definition lex (s : string) : option (list tok) := lex_lines (split_on is_nl (explode s)).

(** Fin de fichier des instances SATLIB : une ligne « % », puis seulement des lignes vides ou « 0 ».
    Elle est retirée avant l'analyse d'une CNF ; toute autre ligne après « % » fait refuser le fichier. *)
Definition words (l : list ascii) : list (list ascii) :=
  filter (fun w => negb (Nat.eqb (List.length w) 0)) (split_on is_space l).

Definition is_percent_line (l : list ascii) : bool :=
  match words l with [["%"%char]] => true | _ => false end.

Definition is_trailer_line (l : list ascii) : bool :=
  match words l with [] => true | [["0"%char]] => true | _ => false end.

Fixpoint strip_satlib (ls : list (list ascii)) : list (list ascii) :=
  match ls with
  | [] => []
  | l :: ls' => if is_percent_line l && forallb is_trailer_line ls' then [] else l :: strip_satlib ls'
  end.

(** En-tête « p cnf N M » : première ligne qui n'est ni vide ni un commentaire ; [N] et [M] entiers naturels.
    Rend aussi les lignes qui suivent, où aucune autre ligne [p] n'est admise. *)
Definition is_p_line (l : list ascii) : bool :=
  match l with c :: _ => Ascii.eqb c "p"%char | [] => false end.

Definition nat_word (w : list ascii) : option Z :=
  match w with
  | [] => None
  | _ => if forallb is_digit w then Some (nat_of_digits w) else None
  end.

Definition header_line (l : list ascii) : option (Z * Z) :=
  match words l with
  | [["p"%char]; ["c"%char; "n"%char; "f"%char]; n; m] =>
      match nat_word n, nat_word m with Some n, Some m => Some (n, m) | _, _ => None end
  | _ => None
  end.

Fixpoint read_header (ls : list (list ascii)) : option (Z * Z * list (list ascii)) :=
  match ls with
  | [] => None
  | l :: ls' =>
      if is_p_line l then
        match header_line l with
        | Some h => if existsb is_p_line ls' then None else Some (h, ls')
        | None => None
        end
      else if is_comment_line l || Nat.eqb (List.length (words l)) 0 then read_header ls'
      else None
  end.

Definition dimacs_lines (s : string) : list (list ascii) := strip_satlib (split_on is_nl (explode s)).

(** [N] et [M] annoncés par le texte. *)
Definition dimacs_header (s : string) : option (Z * Z) := option_map fst (read_header (dimacs_lines s)).

(** * Analyse syntaxique *)

(** Entiers jusqu'au prochain 0. *)
Fixpoint read_ints (ts : list tok) : option (list Z * list tok) :=
  match ts with
  | TInt z :: r =>
      if z =? 0 then Some ([], r)
      else match read_ints r with Some (zs, r') => Some (z :: zs, r') | None => None end
  | _ => None
  end.

Fixpoint parse_cnf_fuel (fuel : nat) (ts : list tok) : option cnf :=
  match ts with
  | [] => Some []
  | _ =>
      match fuel with
      | O => None
      | S fuel' =>
          match read_ints ts with
          | Some (c, r) => match parse_cnf_fuel fuel' r with Some f => Some (c :: f) | None => None end
          | None => None
          end
      end
  end.

Definition parse_dimacs (s : string) : option cnf :=
  match read_header (dimacs_lines s) with
  | Some (_, m, body) =>
      match lex_lines body with
      | Some ts =>
          match parse_cnf_fuel (List.length ts) ts with
          | Some f => if Z.of_nat (List.length f) =? m then Some f else None
          | None => None
          end
      | None => None
      end
  | None => None
  end.

(** Une CNF lue a exactement le nombre de clauses que son en-tête annonce. *)
Lemma parse_dimacs_count : forall s f,
  parse_dimacs s = Some f -> exists n, dimacs_header s = Some (n, Z.of_nat (List.length f)).
Proof.
  intros s f H. unfold parse_dimacs in H. unfold dimacs_header.
  destruct (read_header (dimacs_lines s)) as [[[n m] body]|]; [|discriminate].
  destruct (lex_lines body) as [ts|]; [|discriminate].
  destruct (parse_cnf_fuel (List.length ts) ts) as [g|]; [|discriminate].
  destruct (Z.of_nat (List.length g) =? m) eqn:E; [|discriminate].
  injection H as <-. apply Z.eqb_eq in E. subst m. exists n. reflexivity.
Qed.

Definition all_pos (zs : list Z) : bool := forallb (fun z => 0 <? z) zs.

Fixpoint parse_lrat_fuel (fuel : nat) (ts : list tok) : option (list step) :=
  match ts with
  | [] => Some []
  | _ =>
      match fuel with
      | O => None
      | S fuel' =>
          match ts with
          | TInt id :: TD :: r =>
              match read_ints r with
              | Some (ids, r') =>
                  if (0 <? id) && all_pos ids then
                    match parse_lrat_fuel fuel' r' with
                    | Some p => Some (Del (map Z.to_pos ids) :: p)
                    | None => None
                    end
                  else None
              | None => None
              end
          | TInt id :: r =>
              match read_ints r with
              | Some (c, r1) =>
                  match read_ints r1 with
                  | Some (hs, r2) =>
                      (** indices négatifs (RAT) : refusés *)
                      if (0 <? id) && all_pos hs then
                        match parse_lrat_fuel fuel' r2 with
                        | Some p => Some (Add (Z.to_pos id) c (map Z.to_pos hs) :: p)
                        | None => None
                        end
                      else None
                  | None => None
                  end
              | None => None
              end
          | _ => None
          end
      end
  end.

Definition parse_lrat (s : string) : option (list step) :=
  match lex s with Some ts => parse_lrat_fuel (List.length ts) ts | None => None end.

(** * Vérification de bout en bout *)

(** [Some true] : formule et certificat lus, certificat accepté. *)
Definition check_strings (dimacs lrat : string) : bool :=
  match parse_dimacs dimacs, parse_lrat lrat with
  | Some f, Some p => lrat_check f p
  | _, _ => false
  end.

(** Si le contrôle réussit, la CNF lue depuis le texte est insatisfiable. *)
Theorem check_strings_sound : forall dimacs lrat f,
  parse_dimacs dimacs = Some f -> check_strings dimacs lrat = true -> unsat f.
Proof.
  intros dimacs lrat f Hp Hc. unfold check_strings in Hc. rewrite Hp in Hc.
  destruct (parse_lrat lrat) as [p|]; [|discriminate].
  exact (lrat_check_sound f p Hc).
Qed.

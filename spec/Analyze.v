(** Analyse de conflit à 1-UIP.
    La trace (trail) liste, du plus récent au plus ancien, des entrées [(l, niveau, raison)] : [l] est vrai,
    [raison] = identifiant de la clause qui l'a propagé ([None] pour une décision).
    À partir d'une clause conflit (tous ses littéraux faux), on résout successivement avec les raisons des
    littéraux du niveau courant, du plus récent au plus ancien, jusqu'à ce qu'il n'en reste qu'un (le 1-UIP).
    Les indices LRAT de la clause apprise sont les raisons utilisées, de la plus ancienne à la plus récente,
    puis la clause conflit.
    Correction : la clause apprise n'est ajoutée à la base que si [add_ok] l'accepte ; elle est alors une
    conséquence de la formule ([learn_implied]), quelle que soit la qualité de l'analyse. *)
From Stdlib Require Import ZArith List PArith FMapPositive Bool Lia.
From AizelinSAT Require Import Lrat.
Import ListNotations.
Open Scope Z_scope.

Definition entry := (Z * nat * option positive)%type.
Definition trail := list entry.

Definition e_lit (e : entry) : Z := fst (fst e).
Definition e_lvl (e : entry) : nat := snd (fst e).
Definition e_rsn (e : entry) : option positive := snd e.

(** Affectation portée par la trace. *)
Definition assign (tr : trail) : list Z := map e_lit tr.

(** Niveau d'un littéral faux [l] : niveau de l'entrée qui rend [-l] vrai (0 si absente). *)
Definition lvl_of (tr : trail) (l : Z) : nat :=
  match find (fun e => Z.eqb (e_lit e) (- l)) tr with
  | Some e => e_lvl e
  | None => 0%nat
  end.

Definition mem (x : Z) (c : clause) : bool := existsb (Z.eqb x) c.
Definition drop (x : Z) (c : clause) : clause := filter (fun y => negb (Z.eqb y x)) c.

(** Union sans doublon : les littéraux de [b] absents de [a] sont ajoutés devant [a]. *)
Definition union (a b : clause) : clause :=
  fold_right (fun x acc => if mem x acc then acc else x :: acc) a b.

(** Nombre de littéraux de [c] au niveau [cl]. *)
Definition count_lvl (tr : trail) (cl : nat) (c : clause) : nat :=
  length (filter (fun l => Nat.eqb (lvl_of tr l) cl) c).

(** Parcours de la trace [t] (suffixe de [tr]) ; [cur] = clause courante, [hs] = raisons déjà utilisées
    (la plus ancienne en tête). *)
Fixpoint analyze (d : db) (tr : trail) (cl : nat) (t : trail) (cur : clause) (hs : list positive)
  : option (clause * list positive) :=
  match t with
  | [] => None
  | e :: t' =>
      if negb (Nat.eqb (e_lvl e) cl) then None
      else if negb (mem (- e_lit e) cur) then analyze d tr cl t' cur hs
      else if Nat.eqb (count_lvl tr cl cur) 1%nat then Some (cur, hs)
      else
        match e_rsn e with
        | None => None
        | Some r =>
            match M.find r d with
            | None => None
            | Some rc => analyze d tr cl t' (union (drop (- e_lit e) cur) (drop (e_lit e) rc)) (r :: hs)
            end
        end
  end.

(** Premier niveau de retour : plus grand niveau parmi les littéraux de [c] hors du niveau [cl]. *)
Definition bj_level (tr : trail) (cl : nat) (c : clause) : nat :=
  fold_left Nat.max (map (lvl_of tr) (filter (fun l => negb (Nat.eqb (lvl_of tr l) cl)) c)) 0%nat.

(** Retour en arrière : retire les entrées de niveau > [bj]. *)
Fixpoint backjump (tr : trail) (bj : nat) : trail :=
  match tr with
  | [] => []
  | e :: tr' => if Nat.ltb bj (e_lvl e) then backjump tr' bj else tr
  end.

(** Indices pour un conflit au niveau 0 : toutes les raisons de la trace, de la plus ancienne à la plus récente. *)
Definition l0step (acc : list positive) (e : entry) : list positive :=
  match e_rsn e with Some r => r :: acc | None => acc end.

Definition level0_hints (tr : trail) : list positive := fold_left l0step tr [].

(** Niveau d'une clause entièrement fausse sous [tr] : plus grand niveau de ses littéraux (0 si vide). *)
Definition clause_lvl (tr : trail) (c : clause) : nat := fold_left Nat.max (map (lvl_of tr) c) 0%nat.

Arguments clause_lvl : simpl never.

(** Résultat d'apprentissage : clause apprise et indices LRAT (la clause conflit [ci] en dernier). *)
Definition learn (d : db) (tr : trail) (cl : nat) (ci : positive) : option (clause * list positive) :=
  match M.find ci d with
  | None => None
  | Some cc =>
      match analyze d tr cl tr cc [] with
      | Some (c, hs) => Some (c, hs ++ [ci])
      | None => None
      end
  end.

(** * Propriétés *)

(** Le résultat de l'analyse est un 1-UIP : exactement un littéral au niveau du conflit. *)
Lemma analyze_uip : forall d tr cl t cur hs c hs',
  analyze d tr cl t cur hs = Some (c, hs') -> count_lvl tr cl c = 1%nat.
Proof.
  intros d tr cl t. induction t as [|e t IH]; intros cur hs c hs' H; simpl in H.
  - discriminate.
  - destruct (Nat.eqb (e_lvl e) cl); simpl in H; [|discriminate].
    destruct (mem (- e_lit e) cur); simpl in H.
    + destruct (Nat.eqb (count_lvl tr cl cur) 1%nat) eqn:Hc.
      * injection H as <- <-. apply Nat.eqb_eq. exact Hc.
      * destruct (e_rsn e) as [r|]; [|discriminate].
        destruct (M.find r d) as [rc|]; [|discriminate].
        exact (IH _ _ _ _ H).
    + exact (IH _ _ _ _ H).
Qed.

(** Une clause apprise acceptée par le vérificateur est une conséquence de la formule. *)
Lemma learn_implied : forall f d tr cl ci c hs id,
  db_implied f d -> learn d tr cl ci = Some (c, hs) ->
  add_ok d id c hs = true -> implies f c.
Proof.
  intros f d tr cl ci c hs id Hd _ Hok. exact (add_ok_implies f d id c hs Hd Hok).
Qed.

(** ... et la base augmentée reste impliquée. *)
Lemma learn_db_implied : forall f d tr cl ci c hs id,
  db_implied f d -> learn d tr cl ci = Some (c, hs) ->
  add_ok d id c hs = true -> db_implied f (M.add id c d).
Proof.
  intros f d tr cl ci c hs id Hd Hl Hok.
  apply add_implied; [exact Hd|]. exact (learn_implied f d tr cl ci c hs id Hd Hl Hok).
Qed.

Print Assumptions analyze_uip.
Print Assumptions learn_db_implied.

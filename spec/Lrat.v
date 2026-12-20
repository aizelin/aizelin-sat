(** Vérificateur de certificats LRAT (fragment RUP) et sa correction.
    Littéraux = entiers non nuls (convention DIMACS) ; une preuve acceptée établit l'insatisfiabilité. *)
From Stdlib Require Import ZArith List PArith FMapPositive Bool Lia.
Import ListNotations.
Open Scope Z_scope.

Module M := PositiveMap.

(** * Sémantique *)

Definition clause := list Z.
Definition cnf := list clause.
Definition valuation := Z -> bool.

(** Valeur d'un littéral : [l > 0] est la variable [l], [l < 0] sa négation. *)
Definition eval_lit (v : valuation) (l : Z) : bool :=
  if l >? 0 then v l else negb (v (- l)).

Definition sat_clause (v : valuation) (c : clause) : Prop :=
  exists l, In l c /\ eval_lit v l = true.
Definition sat_cnf (v : valuation) (f : cnf) : Prop :=
  forall c, In c f -> sat_clause v c.
Definition satisfiable (f : cnf) : Prop := exists v, sat_cnf v f.
Definition unsat (f : cnf) : Prop := ~ satisfiable f.
Definition implies (f : cnf) (c : clause) : Prop :=
  forall v, sat_cnf v f -> sat_clause v c.

Lemma eval_neg : forall v l, l <> 0 -> eval_lit v (- l) = negb (eval_lit v l).
Proof.
  intros v l H. unfold eval_lit.
  destruct (Z.gtb_spec l 0) as [Hp|Hn].
  - destruct (Z.gtb_spec (- l) 0) as [H1|H1]; [lia|].
    rewrite Z.opp_involutive. reflexivity.
  - destruct (Z.gtb_spec (- l) 0) as [H1|H1]; [|lia].
    rewrite negb_involutive. reflexivity.
Qed.

Lemma sat_clause_iff : forall v c,
  sat_clause v c <-> existsb (eval_lit v) c = true.
Proof.
  intros v c. rewrite existsb_exists. unfold sat_clause. reflexivity.
Qed.

(** * Vérificateur *)

(** Littéral déjà vrai / faux sous une liste de littéraux vrais [asg]. Le littéral 0 n'est jamais « faux ». *)
Definition satisfied (asg : list Z) (l : Z) : bool := existsb (Z.eqb l) asg.
Definition falsified (asg : list Z) (l : Z) : bool :=
  negb (l =? 0) && existsb (Z.eqb (- l)) asg.

(** Réduction d'une clause par [asg] : [None] si elle est satisfaite, sinon la liste des littéraux non faux. *)
Fixpoint reduce (asg : list Z) (c : clause) : option (list Z) :=
  match c with
  | [] => Some []
  | l :: c' =>
      if satisfied asg l then None
      else match reduce asg c' with
           | None => None
           | Some r => if falsified asg l then Some r else Some (l :: r)
           end
  end.

Definition db := M.t clause.

(** Chaîne de propagation unitaire (RUP) : chaque indice désigne une clause de la base, unitaire sous [asg]
    (le littéral restant est ajouté à [asg]) ; la chaîne s'arrête sur une clause falsifiée. *)
Fixpoint rup (d : db) (asg : list Z) (hints : list positive) : bool :=
  match hints with
  | [] => false
  | h :: hs =>
      match M.find h d with
      | None => false
      | Some c =>
          match reduce asg c with
          | Some [] => true
          | Some [l] => rup d (l :: asg) hs
          | _ => false
          end
      end
  end.

Inductive step :=
  | Add (id : positive) (c : clause) (hints : list positive)
  | Del (ids : list positive).

Definition nonzero_clause (c : clause) : bool := forallb (fun l => negb (l =? 0)) c.

(** Acceptation d'un ajout : littéraux non nuls, identifiant neuf, chaîne RUP depuis la négation de [c]. *)
Definition add_ok (d : db) (id : positive) (c : clause) (hints : list positive) : bool :=
  nonzero_clause c
  && (match M.find id d with None => true | Some _ => false end)
  && rup d (map Z.opp c) hints.

Definition delete (d : db) (ids : list positive) : db :=
  fold_left (fun d i => M.remove i d) ids d.

(** Exécute les pas ; vrai ssi un ajout valide de la clause vide termine la preuve. *)
Fixpoint run (d : db) (p : list step) : bool :=
  match p with
  | [] => false
  | Add id c hs :: rest =>
      if add_ok d id c hs then
        match c with [] => true | _ => run (M.add id c d) rest end
      else false
  | Del ids :: rest => run (delete d ids) rest
  end.

(** Base initiale : clause d'indice [i] = [i]-ème clause de la CNF (à partir de 1). *)
Fixpoint load (f : cnf) (i : positive) (d : db) : db :=
  match f with
  | [] => d
  | c :: f' => load f' (Pos.succ i) (M.add i c d)
  end.

Definition lrat_check (f : cnf) (p : list step) : bool := run (load f 1%positive (M.empty clause)) p.

(** * Correction *)

(** Toute clause de la base est impliquée par [f]. *)
Definition db_implied (f : cnf) (d : db) : Prop :=
  forall id c, M.find id d = Some c -> implies f c.

Lemma reduce_sound : forall v asg c r,
  (forall l, In l asg -> eval_lit v l = true) ->
  reduce asg c = Some r -> sat_clause v c ->
  exists l, In l r /\ eval_lit v l = true.
Proof.
  intros v asg. induction c as [|l c IH]; intros r Hasg Hr Hs.
  - destruct Hs as [l [[] _]].
  - simpl in Hr.
    destruct (satisfied asg l) eqn:Hsat; [discriminate|].
    destruct (reduce asg c) as [r'|] eqn:Hrc; [|discriminate].
    destruct (falsified asg l) eqn:Hf.
    + injection Hr as <-.
      unfold falsified in Hf. apply andb_prop in Hf as [Hl0 Hex].
      apply negb_true_iff in Hl0. apply Z.eqb_neq in Hl0.
      apply existsb_exists in Hex as [x [Hx Hxe]]. apply Z.eqb_eq in Hxe. subst x.
      pose proof (Hasg _ Hx) as Hv. rewrite eval_neg in Hv by assumption.
      apply negb_true_iff in Hv.
      destruct Hs as [m [[->|Hin] Hm]]; [congruence|].
      apply (IH r' Hasg eq_refl). exists m. auto.
    + injection Hr as <-.
      destruct Hs as [m [[->|Hin] Hm]].
      * exists m. simpl. auto.
      * destruct (IH r' Hasg eq_refl) as [k [Hk Hkv]]; [exists m; auto|].
        exists k. simpl. auto.
Qed.

(** Si [v] satisfait la base et [asg], la chaîne ne peut pas réussir. *)
Lemma rup_sound : forall v d hints asg,
  (forall id c, M.find id d = Some c -> sat_clause v c) ->
  (forall l, In l asg -> eval_lit v l = true) ->
  rup d asg hints = true -> False.
Proof.
  intros v d hints. induction hints as [|h hs IH]; intros asg Hd Hasg Hr.
  - discriminate.
  - simpl in Hr. destruct (M.find h d) as [c|] eqn:Hf; [|discriminate].
    destruct (reduce asg c) as [r|] eqn:Hred; [|discriminate].
    pose proof (reduce_sound v asg c r Hasg Hred (Hd _ _ Hf)) as [k [Hk Hkv]].
    destruct r as [|l [|l2 r2]].
    + destruct Hk.
    + destruct Hk as [<-|[]].
      apply (IH (l :: asg) Hd); [|exact Hr].
      intros m [<-|Hm]; [exact Hkv|apply Hasg; exact Hm].
    + discriminate.
Qed.

(** Un ajout accepté est impliqué par la CNF. *)
Lemma add_ok_implies : forall f d id c hints,
  db_implied f d -> add_ok d id c hints = true -> implies f c.
Proof.
  intros f d id c hints Hd Hok v Hv.
  unfold add_ok in Hok. apply andb_prop in Hok as [Hok Hrup].
  apply andb_prop in Hok as [Hnz _].
  destruct (existsb (eval_lit v) c) eqn:He.
  - apply sat_clause_iff. exact He.
  - exfalso. apply (rup_sound v d hints (map Z.opp c)) in Hrup; [exact Hrup| |].
    + intros id' c' Hf. apply (Hd id' c' Hf v Hv).
    + intros l Hl. apply in_map_iff in Hl as [m [<- Hm]].
      unfold nonzero_clause in Hnz. rewrite forallb_forall in Hnz.
      pose proof (Hnz m Hm) as Hm0. apply negb_true_iff in Hm0. apply Z.eqb_neq in Hm0.
      rewrite eval_neg by assumption.
      assert (Hne : eval_lit v m = false).
      { destruct (eval_lit v m) eqn:E; [|reflexivity].
        exfalso. assert (existsb (eval_lit v) c = true) by (apply existsb_exists; eauto).
        congruence. }
      rewrite Hne. reflexivity.
Qed.

Lemma add_implied : forall f d id c,
  db_implied f d -> implies f c -> db_implied f (M.add id c d).
Proof.
  intros f d id c Hd Hc id' c' Hf.
  destruct (Pos.eq_dec id' id) as [->|Hne].
  - rewrite M.gss in Hf. injection Hf as <-. exact Hc.
  - rewrite M.gso in Hf by exact Hne. exact (Hd _ _ Hf).
Qed.

Lemma delete_implied : forall f ids d,
  db_implied f d -> db_implied f (delete d ids).
Proof.
  intros f ids. unfold delete.
  induction ids as [|i ids IH]; intros d Hd; simpl; [exact Hd|].
  apply IH. intros id c Hf.
  destruct (Pos.eq_dec id i) as [->|Hne].
  - rewrite M.grs in Hf. discriminate.
  - rewrite M.gro in Hf by exact Hne. exact (Hd _ _ Hf).
Qed.

Lemma run_sound : forall f p d,
  db_implied f d -> run d p = true -> unsat f.
Proof.
  intros f p. induction p as [|s p IH]; intros d Hd Hr.
  - discriminate.
  - destruct s as [id c hs|ids]; simpl in Hr.
    + destruct (add_ok d id c hs) eqn:Hok; [|discriminate].
      pose proof (add_ok_implies f d id c hs Hd Hok) as Himp.
      destruct c as [|l c'].
      * intros [v Hv]. destruct (Himp v Hv) as [l [[] _]].
      * exact (IH _ (add_implied f d id _ Hd Himp) Hr).
    + exact (IH _ (delete_implied f ids d Hd) Hr).
Qed.

Lemma load_implied : forall f0 f i d,
  (forall c, In c f -> In c f0) -> db_implied f0 d -> db_implied f0 (load f i d).
Proof.
  intros f0 f. induction f as [|c f IH]; intros i d Hin Hd; simpl; [exact Hd|].
  apply IH; [intros c' H'; apply Hin; right; exact H'|].
  apply add_implied; [exact Hd|].
  intros v Hv. apply Hv. apply Hin. left. reflexivity.
Qed.

(** Théorème principal : un certificat accepté réfute la formule. *)
Theorem lrat_check_sound : forall f p, lrat_check f p = true -> unsat f.
Proof.
  intros f p H. unfold lrat_check in H.
  refine (run_sound f p _ _ H).
  apply load_implied; [intros c Hc; exact Hc|].
  intros id c Hf. rewrite M.gempty in Hf. discriminate.
Qed.

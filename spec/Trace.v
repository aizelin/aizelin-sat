(** Invariants de trace du solveur CDCL et non-refus de la clause apprise.
    La trace liste, du plus récent au plus ancien, des entrées [(l, niveau, raison)].
    Invariants : [trail_ok] (chaque littéral est libre au moment où il est posé ; sa raison est une clause de la
    base, unitaire sous les entrées plus anciennes), [lvl_ok] (niveaux décroissants de la tête vers la queue ;
    une décision est seule à son niveau et son niveau est > 0), [lv_le] (borne sur les niveaux).
    Théorème principal : [learn_never_refused] -- sur un conflit, l'analyse 1-UIP réussit et sa clause passe [add_ok]. *)
From Stdlib Require Import ZArith List PArith FMapPositive Bool Lia.
From AizelinSAT Require Import Lrat Dpll Analyze.
Import ListNotations.
Open Scope Z_scope.

Arguments analyze : simpl never.

(** * Définitions *)

(** Clauses de la base indexée : sans littéral 0 et sans doublon. *)
Definition cl_wf (K : indexed) : Prop :=
  forall i c, In (i, c) K -> (forall l, In l c -> l <> 0) /\ NoDup c.

Fixpoint trail_ok (K : indexed) (tr : trail) : Prop :=
  match tr with
  | [] => True
  | e :: t => trail_ok K t /\ okb (assign t) (e_lit e) /\
      (forall i, e_rsn e = Some i ->
         exists c, In (i, c) K /\ reduce (assign t) c = Some [e_lit e])
  end.

Fixpoint lvl_ok (tr : trail) : Prop :=
  match tr with
  | [] => True
  | e :: t => lvl_ok t /\ (forall e', In e' t -> (e_lvl e' <= e_lvl e)%nat) /\
      match e_rsn e with
      | None => (0 < e_lvl e)%nat /\ (forall e', In e' t -> (e_lvl e' < e_lvl e)%nat)
      | Some _ => True
      end
  end.

Definition lv_le (tr : trail) (L : nat) : Prop := forall e, In e tr -> (e_lvl e <= L)%nat.

(** * Affectation portée par la trace *)

Lemma assign_cons : forall e t, assign (e :: t) = e_lit e :: assign t.
Proof. reflexivity. Qed.

Lemma trail_ok_cons_ : forall K tr, trail_ok K tr -> cons_ (assign tr).
Proof.
  intros K tr. induction tr as [|e t IH]; intros H.
  - intros x [].
  - destruct H as [Ht [Hokb _]]. rewrite assign_cons. exact (okb_cons _ _ (IH Ht) Hokb).
Qed.

Lemma trail_ok_nodup : forall K tr, trail_ok K tr -> NoDup (assign tr).
Proof.
  intros K tr. induction tr as [|e t IH]; intros H; simpl.
  - constructor.
  - destruct H as [Ht [[_ [Hn _]] _]]. constructor; [exact Hn|exact (IH Ht)].
Qed.

Lemma assign_sub : forall t tr y, (forall e, In e t -> In e tr) -> In y (assign t) -> In y (assign tr).
Proof.
  intros t tr y Hsub Hy. unfold assign in *. apply in_map_iff in Hy as [e [<- He]].
  apply in_map_iff. exists e. split; [reflexivity|apply Hsub, He].
Qed.

(** * Niveaux *)

Lemma map_inj_nodup : forall (A B : Type) (f : A -> B) (l : list A) a b,
  NoDup (map f l) -> In a l -> In b l -> f a = f b -> a = b.
Proof.
  intros A B f l. induction l as [|x l IH]; intros a b Hnd Ha Hb Hab; [destruct Ha|].
  simpl in Hnd. inversion Hnd as [|? ? Hx Hnd']; subst.
  destruct Ha as [Ha|Ha], Hb as [Hb|Hb].
  - subst. reflexivity.
  - exfalso. apply Hx. subst. rewrite Hab. apply in_map. exact Hb.
  - exfalso. apply Hx. subst. rewrite <- Hab. apply in_map. exact Ha.
  - exact (IH a b Hnd' Ha Hb Hab).
Qed.

(** Le niveau de [-e_lit e] est le niveau de l'entrée [e], si les littéraux de la trace sont distincts. *)
Lemma lvl_of_in : forall tr e, NoDup (assign tr) -> In e tr -> lvl_of tr (- e_lit e) = e_lvl e.
Proof.
  intros tr e Hnd Hin. unfold lvl_of. rewrite Z.opp_involutive.
  destruct (find (fun e0 => Z.eqb (e_lit e0) (e_lit e)) tr) as [e'|] eqn:Ef.
  - apply find_some in Ef as [Hin' Hp]. apply Z.eqb_eq in Hp.
    assert (e' = e) as ->.
    { exact (map_inj_nodup _ _ e_lit tr e' e Hnd Hin' Hin Hp). }
    reflexivity.
  - exfalso. pose proof (find_none _ _ Ef e Hin) as H. cbv beta in H. rewrite Z.eqb_refl in H. discriminate.
Qed.

Lemma lvl_of_assign : forall tr t m, NoDup (assign tr) -> (forall e, In e t -> In e tr) ->
  In (- m) (assign t) -> exists e, In e t /\ lvl_of tr m = e_lvl e.
Proof.
  intros tr t m Hnd Hsub H. unfold assign in H. apply in_map_iff in H as [e [He Hin]].
  exists e. split; [exact Hin|].
  assert (m = - e_lit e) as -> by lia.
  exact (lvl_of_in tr e Hnd (Hsub e Hin)).
Qed.

(** * Comptage *)

Lemma count_ge1 : forall tr L c, (1 <= count_lvl tr L c)%nat ->
  exists m, In m c /\ lvl_of tr m = L.
Proof.
  intros tr L c H. unfold count_lvl in H.
  destruct (filter (fun l => Nat.eqb (lvl_of tr l) L) c) as [|m r] eqn:Ef; [simpl in H; lia|].
  exists m. assert (Hm : In m (filter (fun l => Nat.eqb (lvl_of tr l) L) c)) by (rewrite Ef; left; reflexivity).
  apply filter_In in Hm as [Hm Hp]. apply Nat.eqb_eq in Hp. auto.
Qed.

Lemma count_ge1_intro : forall tr L c m, In m c -> lvl_of tr m = L -> (1 <= count_lvl tr L c)%nat.
Proof.
  intros tr L c m Hm Hl. unfold count_lvl.
  destruct (filter (fun l => Nat.eqb (lvl_of tr l) L) c) as [|x r] eqn:Ef; [|simpl; lia].
  exfalso. assert (Hin : In m (filter (fun l => Nat.eqb (lvl_of tr l) L) c)).
  { apply filter_In. split; [exact Hm|]. apply Nat.eqb_eq. exact Hl. }
  rewrite Ef in Hin. destruct Hin.
Qed.

Lemma len_le1 : forall (l : list Z) x, NoDup l -> (forall a, In a l -> a = x) -> (length l <= 1)%nat.
Proof.
  intros l x Hnd H. destruct l as [|a [|b r]]; simpl; [lia|lia|].
  exfalso. inversion Hnd as [|? ? Hn _]; subst.
  apply Hn. left. rewrite (H a (or_introl eq_refl)), (H b (or_intror (or_introl eq_refl))). reflexivity.
Qed.

Lemma count_le1 : forall tr L c x, NoDup c -> (forall m, In m c -> lvl_of tr m = L -> m = x) ->
  (count_lvl tr L c <= 1)%nat.
Proof.
  intros tr L c x Hnd H. unfold count_lvl.
  apply (len_le1 _ x); [apply NoDup_filter; exact Hnd|].
  intros a Ha. apply filter_In in Ha as [Ha Hp]. apply Nat.eqb_eq in Hp. exact (H a Ha Hp).
Qed.

(** * Ensembles de littéraux *)

Lemma mem_iff : forall x c, mem x c = true <-> In x c.
Proof.
  intros x c. unfold mem. rewrite existsb_exists. split.
  - intros [y [Hy He]]. apply Z.eqb_eq in He. subst. exact Hy.
  - intros H. exists x. split; [exact H|apply Z.eqb_refl].
Qed.

Lemma drop_in : forall x c m, In m (drop x c) <-> In m c /\ m <> x.
Proof.
  intros x c m. unfold drop. rewrite filter_In. split.
  - intros [H1 H2]. split; [exact H1|]. apply negb_true_iff, Z.eqb_neq in H2. exact H2.
  - intros [H1 H2]. split; [exact H1|]. apply negb_true_iff, Z.eqb_neq. exact H2.
Qed.

Lemma drop_nodup : forall x c, NoDup c -> NoDup (drop x c).
Proof. intros x c H. unfold drop. apply NoDup_filter. exact H. Qed.

Lemma union_in : forall a b m, In m (union a b) <-> In m a \/ In m b.
Proof.
  intros a b m. induction b as [|x b IH]; simpl.
  - split; [intros H; left; exact H|intros [H|[]]; exact H].
  - destruct (mem x (union a b)) eqn:Hm.
    + apply mem_iff in Hm. split.
      * intros H. destruct (proj1 IH H) as [H1|H1]; [left; exact H1|right; right; exact H1].
      * intros [H|[<-|H]]; [apply IH; left; exact H|exact Hm|apply IH; right; exact H].
    + simpl. split.
      * intros [<-|H]; [right; left; reflexivity|].
        destruct (proj1 IH H) as [H1|H1]; [left; exact H1|right; right; exact H1].
      * intros [H|[<-|H]]; [right; apply IH; left; exact H|left; reflexivity|right; apply IH; right; exact H].
Qed.

Lemma union_nodup : forall a b, NoDup a -> NoDup (union a b).
Proof.
  intros a b Ha. induction b as [|x b IH]; simpl; [exact Ha|].
  destruct (mem x (union a b)) eqn:Hm; [exact IH|].
  constructor; [|exact IH]. intros H. apply mem_iff in H. congruence.
Qed.

(** * Lemmes sur [reduce] *)

Lemma reduce_some : forall a c r, reduce a c = Some r ->
  forall x, In x c -> In x r \/ falsified a x = true.
Proof.
  intros a c. induction c as [|m c IH]; intros r H x Hx; [destruct Hx|].
  simpl in H. destruct (satisfied a m) eqn:Hs; [discriminate|].
  destruct (reduce a c) as [r'|] eqn:Hrc; [|discriminate].
  destruct (falsified a m) eqn:Hf; injection H as <-.
  - destruct Hx as [Hx|Hx]; [subst; right; exact Hf|].
    destruct (IH r' eq_refl x Hx) as [H1|H1]; [left; exact H1|right; exact H1].
  - destruct Hx as [Hx|Hx]; [subst; left; left; reflexivity|].
    destruct (IH r' eq_refl x Hx) as [H1|H1]; [left; right; exact H1|right; exact H1].
Qed.

Lemma reduce_in : forall a c r, reduce a c = Some r -> forall x, In x r -> In x c.
Proof.
  intros a c. induction c as [|m c IH]; intros r H x Hx; simpl in H.
  - injection H as <-. destruct Hx.
  - destruct (satisfied a m) eqn:Hs; [discriminate|].
    destruct (reduce a c) as [r'|] eqn:Hrc; [|discriminate].
    destruct (falsified a m) eqn:Hf; injection H as <-.
    + right. exact (IH r' eq_refl x Hx).
    + destruct Hx as [<-|Hx]; [left; reflexivity|right; exact (IH r' eq_refl x Hx)].
Qed.

Lemma reduce_nil_dec : forall a c, reduce a c = Some [] -> forall y, In y c -> falsified a y = true.
Proof.
  intros a c H y Hy. destruct (reduce_some a c [] H y Hy) as [[]|H1]. exact H1.
Qed.

Lemma reduce_unit_dec : forall a c l, reduce a c = Some [l] ->
  In l c /\ forall x, In x c -> x = l \/ falsified a x = true.
Proof.
  intros a c l H. split.
  - exact (reduce_in a c [l] H l (or_introl eq_refl)).
  - intros x Hx. destruct (reduce_some a c [l] H x Hx) as [[<-|[]]|H1]; [left; reflexivity|right; exact H1].
Qed.

Lemma not_in_satisfied : forall a x, ~ In x a -> satisfied a x = false.
Proof.
  intros a x H. destruct (satisfied a x) eqn:E; [|reflexivity]. exfalso. apply H. exact (satisfied_in _ _ E).
Qed.

Lemma not_in_falsified : forall a x, ~ In (- x) a -> falsified a x = false.
Proof.
  intros a x H. destruct (falsified a x) eqn:E; [|reflexivity]. exfalso. apply H. exact (falsified_in _ _ E).
Qed.

Lemma reduce_nil_intro : forall a c,
  (forall x, In x c -> x <> 0 /\ In (- x) a /\ ~ In x a) -> reduce a c = Some [].
Proof.
  intros a c. induction c as [|m c IH]; intros H; [reflexivity|].
  destruct (H m (or_introl eq_refl)) as [H0 [H1 H2]].
  simpl. rewrite (not_in_satisfied a m H2).
  rewrite IH by (intros y Hy; apply H; right; exact Hy).
  rewrite (falsified_true a m H0 H1). reflexivity.
Qed.

Lemma reduce_unit_intro : forall a c l, NoDup c -> (forall x, In x c -> x <> 0) -> In l c ->
  ~ In l a -> ~ In (- l) a ->
  (forall x, In x c -> x <> l -> In (- x) a /\ ~ In x a) -> reduce a c = Some [l].
Proof.
  intros a c. induction c as [|m c IH]; intros l Hnd Hnz Hin Hl Hnl Hrest; [destruct Hin|].
  inversion Hnd as [|? ? Hm Hnd']; subst.
  destruct (Z.eq_dec m l) as [->|Hne].
  - simpl. rewrite (not_in_satisfied a l Hl).
    assert (Hr : reduce a c = Some []).
    { apply reduce_nil_intro. intros x Hx. split; [apply Hnz; right; exact Hx|].
      assert (x <> l) by (intros ->; exact (Hm Hx)).
      destruct (Hrest x (or_intror Hx) H) as [H1 H2]. split; assumption. }
    rewrite Hr. rewrite (not_in_falsified a l Hnl). reflexivity.
  - simpl. destruct (Hrest m (or_introl eq_refl) Hne) as [H1 H2].
    rewrite (not_in_satisfied a m H2).
    assert (Hr : reduce a c = Some [l]).
    { apply IH; [exact Hnd'|intros y Hy; apply Hnz; right; exact Hy| | exact Hl | exact Hnl |].
      - destruct Hin as [->|Hin]; [contradiction|exact Hin].
      - intros x Hx Hxl. exact (Hrest x (or_intror Hx) Hxl). }
    rewrite Hr. rewrite (falsified_true a m (Hnz m (or_introl eq_refl)) H1). reflexivity.
Qed.

(** * Chaîne de propagation *)

Fixpoint chain (d : db) (a : list Z) (hs : list positive) : option (list Z) :=
  match hs with
  | [] => Some a
  | h :: hs' =>
      match M.find h d with
      | Some c => match reduce a c with Some [l] => chain d (l :: a) hs' | _ => None end
      | None => None
      end
  end.

Lemma chain_app : forall hs1 hs2 d a,
  chain d a (hs1 ++ hs2) = match chain d a hs1 with Some a1 => chain d a1 hs2 | None => None end.
Proof.
  induction hs1 as [|h hs1 IH]; intros hs2 d a; simpl; [reflexivity|].
  destruct (M.find h d) as [c|]; [|reflexivity].
  destruct (reduce a c) as [[|l [|l2 r]]|]; try reflexivity. apply IH.
Qed.

Lemma rup_chain_end : forall hs d a a1 h c,
  chain d a hs = Some a1 -> M.find h d = Some c -> reduce a1 c = Some [] -> rup d a (hs ++ [h]) = true.
Proof.
  induction hs as [|h' hs IH]; intros d a a1 h c Hch Hf Hr; simpl in Hch.
  - injection Hch as <-. simpl. rewrite Hf, Hr. reflexivity.
  - simpl. destruct (M.find h' d) as [c'|]; [|discriminate].
    destruct (reduce a c') as [[|l [|l2 r]]|]; try discriminate.
    exact (IH d (l :: a) a1 h c Hch Hf Hr).
Qed.

(** * Équations de [analyze] *)

Lemma analyze_nil : forall d tr cl cur hs, analyze d tr cl [] cur hs = None.
Proof. reflexivity. Qed.

Lemma analyze_cons : forall d tr cl e t cur hs,
  analyze d tr cl (e :: t) cur hs =
  if negb (Nat.eqb (e_lvl e) cl) then None
  else if negb (mem (- e_lit e) cur) then analyze d tr cl t cur hs
  else if Nat.eqb (count_lvl tr cl cur) 1%nat then Some (cur, hs)
  else
    match e_rsn e with
    | None => None
    | Some r =>
        match M.find r d with
        | None => None
        | Some rc => analyze d tr cl t (union (drop (- e_lit e) cur) (drop (e_lit e) rc)) (r :: hs)
        end
    end.
Proof. reflexivity. Qed.

(** Si [c] compte au moins deux littéraux au niveau [L], l'un d'eux diffère de [x]. *)
Lemma count_ge2_ex : forall tr L c x, NoDup c -> (1 <= count_lvl tr L c)%nat -> count_lvl tr L c <> 1%nat ->
  exists m, In m c /\ lvl_of tr m = L /\ m <> x.
Proof.
  intros tr L c x Hnd H1 H2.
  destruct (filter (fun m => Nat.eqb (lvl_of tr m) L && negb (Z.eqb m x)) c) as [|m r] eqn:Ef.
  - exfalso. apply H2. pose proof (count_le1 tr L c x Hnd) as Hle.
    assert (Hc : (count_lvl tr L c <= 1)%nat).
    { apply Hle. intros m Hm Hl. destruct (Z.eq_dec m x) as [E|E]; [exact E|exfalso].
      assert (Hin : In m (filter (fun m => Nat.eqb (lvl_of tr m) L && negb (Z.eqb m x)) c)).
      { apply filter_In. split; [exact Hm|]. apply andb_true_iff. split; [apply Nat.eqb_eq; exact Hl|].
        apply negb_true_iff, Z.eqb_neq. exact E. }
      rewrite Ef in Hin. destruct Hin. }
    lia.
  - assert (Hm : In m (filter (fun m => Nat.eqb (lvl_of tr m) L && negb (Z.eqb m x)) c)) by (rewrite Ef; left; reflexivity).
    apply filter_In in Hm as [Hm Hp]. apply andb_true_iff in Hp as [Hp1 Hp2].
    apply Nat.eqb_eq in Hp1. apply negb_true_iff, Z.eqb_neq in Hp2. exists m. auto.
Qed.

(** * Totalité de l'analyse *)

Lemma analyze_total : forall K d tr L, inc K d -> NoDup (assign tr) ->
  forall t, (forall e, In e t -> In e tr) -> trail_ok K t -> lvl_ok t -> lv_le t L ->
  forall cur hs, NoDup cur ->
  (forall m, In m cur -> lvl_of tr m = L -> In (- m) (assign t)) ->
  (1 <= count_lvl tr L cur)%nat ->
  exists c hs', analyze d tr L t cur hs = Some (c, hs').
Proof.
  intros K d tr L Hinc Hnd t. induction t as [|e t IH]; intros Hsub Hok Hlo Hle cur hs Hcnd S1 S2.
  - exfalso. destruct (count_ge1 _ _ _ S2) as [m [Hm Hl]]. exact (S1 m Hm Hl).
  - destruct (count_ge1 _ _ _ S2) as [m0 [Hm0 Hl0]].
    pose proof (S1 m0 Hm0 Hl0) as H0.
    destruct (lvl_of_assign tr (e :: t) m0 Hnd Hsub H0) as [e' [He' Hle']].
    destruct Hok as [Hok' [Hokb Hrsn]]. destruct Hlo as [Hlo' [Hge Hrsn_l]].
    assert (Hel : e_lvl e = L).
    { assert (e_lvl e' <= e_lvl e)%nat by (destruct He' as [<-|He']; [lia|exact (Hge e' He')]).
      assert (e_lvl e <= L)%nat by (apply Hle; left; reflexivity). lia. }
    rewrite analyze_cons. rewrite Hel, Nat.eqb_refl. cbn [negb].
    destruct (mem (- e_lit e) cur) eqn:Hmem.
    + cbn [negb]. destruct (Nat.eqb (count_lvl tr L cur) 1%nat) eqn:Hc.
      * eexists; eexists; reflexivity.
      * apply Nat.eqb_neq in Hc.
        destruct (e_rsn e) as [r|] eqn:Er.
        -- destruct (Hrsn r eq_refl) as [c0 [Hc0 Hred]].
           pose proof (Hinc r c0 Hc0) as Hf. rewrite Hf.
           destruct (reduce_unit_dec _ _ _ Hred) as [Hpin Hall].
           destruct (count_ge2_ex tr L cur (- e_lit e) Hcnd S2 Hc) as [m [Hm [Hlm Hne]]].
           apply (IH (fun e0 H0 => Hsub e0 (or_intror H0)) Hok' Hlo' (fun e0 H0 => Hle e0 (or_intror H0))).
           ++ apply union_nodup, drop_nodup, Hcnd.
           ++ intros m1 Hm1 Hl1. apply union_in in Hm1. destruct Hm1 as [Hm1|Hm1].
              ** apply drop_in in Hm1 as [Hm1 Hne1]. pose proof (S1 m1 Hm1 Hl1) as H1.
                 rewrite assign_cons in H1. destruct H1 as [H1|H1]; [lia|exact H1].
              ** apply drop_in in Hm1 as [Hm1 Hne1]. destruct (Hall m1 Hm1) as [E|Hf1]; [contradiction|].
                 exact (falsified_in _ _ Hf1).
           ++ apply (count_ge1_intro tr L _ m); [apply union_in; left; apply drop_in; split; [exact Hm|exact Hne]|exact Hlm].
        -- exfalso. destruct Hrsn_l as [_ Hlt].
           pose proof (count_le1 tr L cur (- e_lit e) Hcnd) as H1.
           assert (Hc1 : (count_lvl tr L cur <= 1)%nat).
           { apply H1. intros m Hm Hl. pose proof (S1 m Hm Hl) as H2. rewrite assign_cons in H2.
             destruct H2 as [H2|H2]; [lia|exfalso].
             destruct (lvl_of_assign tr t m Hnd (fun e0 H0 => Hsub e0 (or_intror H0)) H2) as [e2 [He2 Hl2]].
             pose proof (Hlt e2 He2). lia. }
           lia.
    + cbn [negb]. apply (IH (fun e0 H0 => Hsub e0 (or_intror H0)) Hok' Hlo' (fun e0 H0 => Hle e0 (or_intror H0)) cur hs Hcnd).
      * intros m Hm Hl. pose proof (S1 m Hm Hl) as H1. rewrite assign_cons in H1.
        destruct H1 as [H1|H1]; [|exact H1]. exfalso.
        assert (m = - e_lit e) as -> by lia. apply mem_iff in Hm. rewrite Hm in Hmem. discriminate.
      * exact S2.
Qed.

(** * Spécification de [analyze] *)

(** Si l'analyse réussit : la clause obtenue est bien formée, et ses indices forment une chaîne de propagation
    qui, depuis la négation de la clause, falsifie la clause de départ [cur]. *)
Lemma analyze_spec : forall K d tr, cl_wf K -> inc K d -> cons_ (assign tr) ->
  forall t, (forall e, In e t -> In e tr) -> trail_ok K t ->
  forall cl cur hs c hs',
  (forall m, In m cur -> m <> 0 /\ In (- m) (assign tr)) -> NoDup cur ->
  analyze d tr cl t cur hs = Some (c, hs') ->
  (forall m, In m c -> m <> 0) /\ NoDup c /\
  (forall m, In m c -> In m cur \/ In (- m) (assign t)) /\
  exists pre A, hs' = pre ++ hs /\ chain d (map Z.opp c) pre = Some A /\
    (forall m, In m cur -> In (- m) A) /\
    (forall x, In x A -> In x (map Z.opp c) \/ In x (assign t)).
Proof.
  intros K d tr Hwf Hinc Hcons t. induction t as [|e t IH]; intros Hsub Hok cl cur hs c hs' Hcur Hnd H.
  - rewrite analyze_nil in H. discriminate.
  - rewrite analyze_cons in H.
    destruct (Nat.eqb (e_lvl e) cl); cbn [negb] in H; [|discriminate].
    destruct Hok as [Hok' [Hokb Hrsn]].
    assert (Hsub' : forall e0, In e0 t -> In e0 tr) by (intros e0 H0; apply Hsub; right; exact H0).
    destruct (mem (- e_lit e) cur) eqn:Hmem; cbn [negb] in H.
    + destruct (Nat.eqb (count_lvl tr cl cur) 1%nat) eqn:Hc.
      * injection H as <- <-.
        split; [intros m Hm; exact (proj1 (Hcur m Hm))|]. split; [exact Hnd|].
        split; [intros m Hm; left; exact Hm|].
        exists [], (map Z.opp cur). split; [reflexivity|]. split; [reflexivity|]. split.
        -- intros m Hm. exact (in_map Z.opp cur m Hm).
        -- intros x Hx. left. exact Hx.
      * destruct (e_rsn e) as [r|] eqn:Er; [|discriminate].
        destruct (M.find r d) as [rc|] eqn:Hf; [|discriminate].
        destruct (Hrsn r eq_refl) as [c0 [Hc0 Hred]].
        pose proof (Hinc r c0 Hc0) as Hf'. rewrite Hf in Hf'.
        assert (E : rc = c0) by congruence. subst rc.
        destruct (Hwf r c0 Hc0) as [Hnz0 Hnd0].
        destruct (reduce_unit_dec _ _ _ Hred) as [Hpin Hall].
        destruct Hokb as [Hp0 [Hpn Hpnn]].
        assert (HpT : In (e_lit e) (assign tr)) by exact (assign_sub (e :: t) tr _ Hsub (or_introl eq_refl)).
        assert (Hcur' : forall m, In m (union (drop (- e_lit e) cur) (drop (e_lit e) c0)) ->
                          m <> 0 /\ In (- m) (assign tr)).
        { intros m Hm. apply union_in in Hm. destruct Hm as [Hm|Hm].
          - apply drop_in in Hm as [Hm _]. exact (Hcur m Hm).
          - apply drop_in in Hm as [Hm Hne]. split; [exact (Hnz0 m Hm)|].
            destruct (Hall m Hm) as [E|Hf1]; [contradiction|].
            exact (assign_sub t tr _ Hsub' (falsified_in _ _ Hf1)). }
        destruct (IH Hsub' Hok' cl _ (r :: hs) c hs' Hcur'
                    (union_nodup _ _ (drop_nodup _ _ Hnd)) H)
          as [H1 [H2 [H3 [pre' [A' [H4 [H5 [H6 H7]]]]]]]].
        assert (Hred' : reduce A' c0 = Some [e_lit e]).
        { apply reduce_unit_intro; [exact Hnd0|exact Hnz0|exact Hpin| | |].
          - intro HA. destruct (H7 _ HA) as [HA1|HA1]; [|exact (Hpn HA1)].
            apply in_map_iff in HA1 as [y [Hy Hyc]].
            assert (y = - e_lit e) as -> by lia.
            destruct (H3 _ Hyc) as [Hy1|Hy1].
            + apply union_in in Hy1 as [Hy1|Hy1]; apply drop_in in Hy1 as [Hy1 Hne]; [contradiction|].
              destruct (Hall _ Hy1) as [E|Hf1]; [lia|].
              apply falsified_in in Hf1. rewrite Z.opp_involutive in Hf1. exact (Hpn Hf1).
            + rewrite Z.opp_involutive in Hy1. exact (Hpn Hy1).
          - intro HA. destruct (H7 _ HA) as [HA1|HA1]; [|exact (Hpnn HA1)].
            apply in_map_iff in HA1 as [y [Hy Hyc]].
            assert (y = e_lit e) as -> by lia.
            destruct (H3 _ Hyc) as [Hy1|Hy1].
            + apply union_in in Hy1 as [Hy1|Hy1]; apply drop_in in Hy1 as [Hy1 Hne]; [|contradiction].
              pose proof (proj2 (Hcur _ Hy1)) as H5'. exact (Hcons _ HpT H5').
            + exact (Hpnn Hy1).
          - intros x Hx Hxp.
            assert (Hxc : In x (union (drop (- e_lit e) cur) (drop (e_lit e) c0))).
            { apply union_in. right. apply drop_in. split; assumption. }
            split; [exact (H6 x Hxc)|].
            assert (Hxt : In (- x) (assign t)).
            { destruct (Hall x Hx) as [E|Hf1]; [contradiction|exact (falsified_in _ _ Hf1)]. }
            assert (Hxtr : In (- x) (assign tr)) by exact (assign_sub t tr _ Hsub' Hxt).
            assert (Hcx : ~ In x (assign tr)) by (intro Hh; exact (Hcons x Hh Hxtr)).
            intro HA. destruct (H7 _ HA) as [HA1|HA1].
            + apply in_map_iff in HA1 as [y [Hy Hyc]].
              destruct (H3 _ Hyc) as [Hy1|Hy1].
              * pose proof (proj2 (Hcur' _ Hy1)) as Hh. rewrite <- Hy in Hcx. exact (Hcx Hh).
              * apply Hcx. rewrite <- Hy. exact (assign_sub t tr _ Hsub' Hy1).
            + exact (Hcx (assign_sub t tr _ Hsub' HA1)). }
        split; [exact H1|]. split; [exact H2|]. split.
        -- intros m Hm. destruct (H3 m Hm) as [Hm1|Hm1].
           ++ apply union_in in Hm1 as [Hm1|Hm1].
              ** apply drop_in in Hm1 as [Hm1 _]. left. exact Hm1.
              ** apply drop_in in Hm1 as [Hm1 Hne]. right. rewrite assign_cons. right.
                 destruct (Hall m Hm1) as [E|Hf1]; [contradiction|exact (falsified_in _ _ Hf1)].
           ++ right. rewrite assign_cons. right. exact Hm1.
        -- exists (pre' ++ [r]), (e_lit e :: A'). split.
           ++ rewrite H4, <- app_assoc. reflexivity.
           ++ split.
              ** rewrite chain_app, H5. simpl. rewrite Hf, Hred'. reflexivity.
              ** split.
                 { intros m Hm. destruct (Z.eq_dec m (- e_lit e)) as [E|Hne].
                   - left. lia.
                   - right. apply H6. apply union_in. left. apply drop_in. split; assumption. }
                 { intros x Hx. destruct Hx as [<-|Hx].
                   - right. rewrite assign_cons. left. reflexivity.
                   - destruct (H7 x Hx) as [H8|H8]; [left; exact H8|right; rewrite assign_cons; right; exact H8]. }
    + cbn [negb] in H.
      destruct (IH Hsub' Hok' cl cur hs c hs' Hcur Hnd H) as [H1 [H2 [H3 [pre [A [H4 [H5 [H6 H7]]]]]]]].
      split; [exact H1|]. split; [exact H2|]. split.
      * intros m Hm. destruct (H3 m Hm) as [Hm1|Hm1]; [left; exact Hm1|right; rewrite assign_cons; right; exact Hm1].
      * exists pre, A. split; [exact H4|]. split; [exact H5|]. split; [exact H6|].
        intros x Hx. destruct (H7 x Hx) as [H8|H8]; [left; exact H8|right; rewrite assign_cons; right; exact H8].
Qed.

(** * Non-refus de la clause apprise *)

Theorem learn_never_refused : forall K d nid tr L ci cc,
  cl_wf K -> inc K d -> fresh d nid -> trail_ok K tr -> lvl_ok tr -> lv_le tr L ->
  In (ci, cc) K -> reduce (assign tr) cc = Some [] -> (1 <= count_lvl tr L cc)%nat ->
  exists c hs, learn d tr L ci = Some (c, hs) /\ add_ok d nid c hs = true /\
    (forall l, In l c -> l <> 0) /\ NoDup c.
Proof.
  intros K d nid tr L ci cc Hwf Hinc Hfr Hok Hlo Hle Hin Hred Hcnt.
  pose proof (Hinc ci cc Hin) as Hf.
  destruct (Hwf ci cc Hin) as [Hnz0 Hnd0].
  pose proof (trail_ok_cons_ K tr Hok) as Hcons.
  pose proof (trail_ok_nodup K tr Hok) as Hndt.
  pose proof (reduce_nil_dec _ _ Hred) as Hfal.
  assert (Hcur : forall m, In m cc -> m <> 0 /\ In (- m) (assign tr)).
  { intros m Hm. split; [exact (Hnz0 m Hm)|exact (falsified_in _ _ (Hfal m Hm))]. }
  destruct (analyze_total K d tr L Hinc Hndt tr (fun e H => H) Hok Hlo Hle cc [] Hnd0
              (fun m Hm _ => proj2 (Hcur m Hm)) Hcnt) as [c [hs' Ha]].
  destruct (analyze_spec K d tr Hwf Hinc Hcons tr (fun e H => H) Hok L cc [] c hs' Hcur Hnd0 Ha)
    as [H1 [H2 [H3 [pre [A [H4 [H5 [H6 H7]]]]]]]].
  exists c, (hs' ++ [ci]). split; [|split; [|split; assumption]].
  - unfold learn. rewrite Hf, Ha. reflexivity.
  - apply add_ok_intro; [exact (Hnz_of c H1)|exact (fresh_none d nid Hfr)|].
    rewrite H4, app_nil_r.
    refine (rup_chain_end pre d _ A ci cc H5 Hf _).
    apply reduce_nil_intro. intros x Hx. split; [exact (Hnz0 x Hx)|]. split; [exact (H6 x Hx)|].
    assert (Hcx : ~ In x (assign tr)) by (intro Hh; exact (Hcons x Hh (proj2 (Hcur x Hx)))).
    intro HA. destruct (H7 _ HA) as [HA1|HA1].
    + apply in_map_iff in HA1 as [y [Hy Hyc]].
      destruct (H3 _ Hyc) as [Hy1|Hy1].
      * pose proof (proj2 (Hcur _ Hy1)) as Hh. rewrite <- Hy in Hcx. exact (Hcx Hh).
      * apply Hcx. rewrite <- Hy. exact Hy1.
    + exact (Hcx HA1).
Qed.

Print Assumptions learn_never_refused.

(** * Boucle : niveau de conflit, retour arrière, niveau 0 *)

Lemma fm_ge_acc : forall l acc, (acc <= fold_left Nat.max l acc)%nat.
Proof.
  induction l as [|x l IH]; intros acc; simpl; [lia|].
  specialize (IH (Nat.max acc x)). lia.
Qed.

Lemma fm_ge_in : forall l acc x, In x l -> (x <= fold_left Nat.max l acc)%nat.
Proof.
  induction l as [|y l IH]; intros acc x Hx; [destruct Hx|]. simpl.
  destruct Hx as [<-|Hx].
  - pose proof (fm_ge_acc l (Nat.max acc y)). lia.
  - exact (IH _ _ Hx).
Qed.

Lemma fm_cases : forall l acc,
  fold_left Nat.max l acc = acc \/ exists x, In x l /\ fold_left Nat.max l acc = x.
Proof.
  induction l as [|y l IH]; intros acc; simpl; [left; reflexivity|].
  destruct (IH (Nat.max acc y)) as [H|[x [Hx H]]].
  - rewrite H. destruct (Nat.max_spec acc y) as [[_ E]|[_ E]]; rewrite E.
    + right. exists y. split; [left; reflexivity|reflexivity].
    + left. reflexivity.
  - right. exists x. split; [right; exact Hx|exact H].
Qed.

Lemma clause_lvl_ge : forall tr c m, In m c -> (lvl_of tr m <= clause_lvl tr c)%nat.
Proof. intros tr c m Hm. unfold clause_lvl. apply fm_ge_in. apply in_map. exact Hm. Qed.

Lemma clause_lvl_ex : forall tr c, (0 < clause_lvl tr c)%nat ->
  exists m, In m c /\ lvl_of tr m = clause_lvl tr c.
Proof.
  intros tr c H. unfold clause_lvl in *.
  destruct (fm_cases (map (lvl_of tr) c) 0%nat) as [E|[x [Hx E]]].
  - rewrite E in H. lia.
  - apply in_map_iff in Hx as [m [Hm Hin]]. exists m. split; [exact Hin|]. rewrite E. exact Hm.
Qed.

Lemma backjump_trail_ok : forall K tr bj, trail_ok K tr -> trail_ok K (backjump tr bj).
Proof.
  intros K tr bj. induction tr as [|e t IH]; intros H; [exact H|].
  cbn [backjump]. destruct (Nat.ltb bj (e_lvl e)); [exact (IH (proj1 H))|exact H].
Qed.

Lemma backjump_lvl_ok : forall tr bj, lvl_ok tr -> lvl_ok (backjump tr bj).
Proof.
  intros tr bj. induction tr as [|e t IH]; intros H; [exact H|].
  cbn [backjump]. destruct (Nat.ltb bj (e_lvl e)); [exact (IH (proj1 H))|exact H].
Qed.

Lemma backjump_sub : forall tr bj e, In e (backjump tr bj) -> In e tr.
Proof.
  induction tr as [|e0 t IH]; intros bj e H; [exact H|].
  cbn [backjump] in H. destruct (Nat.ltb bj (e_lvl e0)); [right; exact (IH _ _ H)|exact H].
Qed.

Lemma backjump_le : forall tr bj, lvl_ok tr -> lv_le (backjump tr bj) bj.
Proof.
  induction tr as [|e t IH]; intros bj Hok; [intros e' []|].
  destruct Hok as [Hok' [Hge _]]. cbn [backjump].
  destruct (Nat.ltb bj (e_lvl e)) eqn:Hlt.
  - exact (IH bj Hok').
  - apply Nat.ltb_ge in Hlt. intros e' [<-|He']; [exact Hlt|]. pose proof (Hge e' He'). lia.
Qed.

Lemma backjump_keep : forall tr bj e, lvl_ok tr -> In e tr -> (e_lvl e <= bj)%nat -> In e (backjump tr bj).
Proof.
  induction tr as [|e0 t IH]; intros bj e Hok Hin Hle; [destruct Hin|].
  destruct Hok as [Hok' [Hge _]]. cbn [backjump].
  destruct (Nat.ltb bj (e_lvl e0)) eqn:Hlt.
  - apply Nat.ltb_lt in Hlt. destruct Hin as [<-|Hin]; [lia|]. exact (IH bj e Hok' Hin Hle).
  - exact Hin.
Qed.

Lemma lvl_ok_rsn : forall tr e, lvl_ok tr -> In e tr -> e_rsn e = None -> (0 < e_lvl e)%nat.
Proof.
  induction tr as [|e0 t IH]; intros e Hok Hin Hr; [destruct Hin|].
  destruct Hok as [Hok' [Hge Hrsn]]. destruct Hin as [<-|Hin].
  - rewrite Hr in Hrsn. exact (proj1 Hrsn).
  - exact (IH e Hok' Hin Hr).
Qed.

Lemma trail_ok_mono : forall K K' tr, (forall x, In x K -> In x K') -> trail_ok K tr -> trail_ok K' tr.
Proof.
  intros K K' tr Hs. induction tr as [|e t IH]; intros H; [exact I|].
  destruct H as [Ht [Hokb Hr]]. split; [exact (IH Ht)|]. split; [exact Hokb|].
  intros i Hi. destruct (Hr i Hi) as [c [Hc Hred]]. exists c. split; [exact (Hs _ Hc)|exact Hred].
Qed.

Lemma lvl_same : forall tr t m, NoDup (assign tr) -> NoDup (assign t) -> (forall e, In e t -> In e tr) ->
  In (- m) (assign t) -> lvl_of t m = lvl_of tr m.
Proof.
  intros tr t m Hnd Hndt Hsub H. unfold assign in H. apply in_map_iff in H as [e [He Hin]].
  assert (m = - e_lit e) as -> by lia.
  rewrite (lvl_of_in t e Hndt Hin), (lvl_of_in tr e Hnd (Hsub e Hin)). reflexivity.
Qed.

(** Un conflit à niveau [L] = [clause_lvl] : après retour au niveau [L], la clause reste fausse et, si
    [L > 0], elle compte au moins un littéral au niveau [L]. *)
Lemma conflict_prep : forall K tr cc, trail_ok K tr -> lvl_ok tr ->
  reduce (assign tr) cc = Some [] -> (forall m, In m cc -> m <> 0) ->
  forall L, L = clause_lvl tr cc ->
  reduce (assign (backjump tr L)) cc = Some [] /\
  ((0 < L)%nat -> (1 <= count_lvl (backjump tr L) L cc)%nat).
Proof.
  intros K tr cc Hok Hlo Hred Hnz L HL.
  pose proof (trail_ok_nodup K tr Hok) as Hnd.
  pose proof (trail_ok_cons_ K tr Hok) as Hcons.
  pose proof (backjump_trail_ok K tr L Hok) as Hok1.
  pose proof (trail_ok_nodup K _ Hok1) as Hnd1.
  pose proof (reduce_nil_dec _ _ Hred) as Hfal.
  assert (Hsub : forall e, In e (backjump tr L) -> In e tr) by (intros e H; exact (backjump_sub tr L e H)).
  assert (Hin1 : forall m, In m cc -> In (- m) (assign (backjump tr L))).
  { intros m Hm. pose proof (falsified_in _ _ (Hfal m Hm)) as H0.
    unfold assign in H0. apply in_map_iff in H0 as [e [He Hin]].
    unfold assign. apply in_map_iff. exists e. split; [exact He|].
    apply backjump_keep; [exact Hlo|exact Hin|].
    assert (Em : m = - e_lit e) by lia.
    pose proof (lvl_of_in tr e Hnd Hin) as Hl. rewrite <- Em in Hl.
    pose proof (clause_lvl_ge tr cc m Hm) as Hg. rewrite <- HL in Hg. lia. }
  split.
  - apply reduce_nil_intro. intros x Hx. split; [exact (Hnz x Hx)|]. split; [exact (Hin1 x Hx)|].
    intro H. exact (Hcons x (assign_sub _ _ _ Hsub H) (falsified_in _ _ (Hfal x Hx))).
  - intros HL0.
    assert (H0 : (0 < clause_lvl tr cc)%nat) by (rewrite <- HL; exact HL0).
    destruct (clause_lvl_ex tr cc H0) as [m [Hm Hl]]. rewrite <- HL in Hl.
    apply (count_ge1_intro (backjump tr L) L cc m Hm).
    rewrite (lvl_same tr (backjump tr L) m Hnd Hnd1 Hsub (Hin1 m Hm)). exact Hl.
Qed.

(** Chaîne de propagation de toutes les raisons d'une trace de niveau 0. *)
Lemma l0_acc : forall tr acc, fold_left l0step tr acc = fold_left l0step tr [] ++ acc.
Proof.
  induction tr as [|e t IH]; intros acc; [reflexivity|].
  cbn [fold_left]. rewrite (IH (l0step acc e)), (IH (l0step [] e)).
  unfold l0step. destruct (e_rsn e); [rewrite <- app_assoc; reflexivity|rewrite app_nil_r; reflexivity].
Qed.

Lemma l0_cons : forall e t,
  level0_hints (e :: t) = level0_hints t ++ match e_rsn e with Some r => [r] | None => [] end.
Proof.
  intros e t. unfold level0_hints. cbn [fold_left]. rewrite (l0_acc t (l0step [] e)).
  reflexivity.
Qed.

Lemma chain_level0 : forall K d tr, inc K d -> trail_ok K tr -> (forall e, In e tr -> e_rsn e <> None) ->
  chain d [] (level0_hints tr) = Some (assign tr).
Proof.
  intros K d. induction tr as [|e t IH]; intros Hinc Hok Hr; [reflexivity|].
  rewrite l0_cons. destruct Hok as [Hok' [Hokb Hrsn]].
  destruct (e_rsn e) as [r|] eqn:Er.
  - rewrite chain_app, (IH Hinc Hok' (fun e0 H => Hr e0 (or_intror H))).
    destruct (Hrsn r eq_refl) as [c [Hc Hred]]. cbn [chain]. rewrite (Hinc r c Hc), Hred. reflexivity.
  - exfalso. exact (Hr e (or_introl eq_refl) Er).
Qed.

(** * Invariant de la boucle *)

Definition Inv (K : indexed) (d : db) (nid : positive) (tr : trail) (lv : nat) : Prop :=
  cl_wf K /\ inc K d /\ fresh d nid /\ trail_ok K tr /\ lvl_ok tr /\ lv_le tr lv.

Lemma inv_unit : forall K d nid tr lv i l c, Inv K d nid tr lv -> In (i, c) K ->
  reduce (assign tr) c = Some [l] -> okb (assign tr) l -> Inv K d nid ((l, lv, Some i) :: tr) lv.
Proof.
  intros K d nid tr lv i l c [Hwf [Hinc [Hfr [Hok [Hlo Hle]]]]] Hin Hred Hokb.
  refine (conj Hwf (conj Hinc (conj Hfr (conj _ (conj _ _))))).
  - refine (conj Hok (conj Hokb _)). intros i0 H. simpl in H. injection H as <-.
    exists c. split; [exact Hin|exact Hred].
  - refine (conj Hlo (conj _ I)). intros e' He'. exact (Hle e' He').
  - intros e [<-|He]; [apply Nat.le_refl|exact (Hle e He)].
Qed.

Lemma inv_branch : forall K d nid tr lv l, Inv K d nid tr lv -> okb (assign tr) l ->
  Inv K d nid ((l, S lv, None) :: tr) (S lv).
Proof.
  intros K d nid tr lv l [Hwf [Hinc [Hfr [Hok [Hlo Hle]]]]] Hokb.
  refine (conj Hwf (conj Hinc (conj Hfr (conj _ (conj _ _))))).
  - refine (conj Hok (conj Hokb _)). intros i0 H. simpl in H. discriminate.
  - refine (conj Hlo (conj _ (conj (Nat.lt_0_succ lv) _))).
    + intros e' He'. exact (le_S _ _ (Hle e' He')).
    + intros e' He'. exact (proj2 (Nat.lt_succ_r _ _) (Hle e' He')).
  - intros e [<-|He]; [apply Nat.le_refl|]. exact (le_S _ _ (Hle e He)).
Qed.

Lemma inv_learn : forall K d nid tr1 c bj, cl_wf K -> inc K d -> fresh d nid -> trail_ok K tr1 -> lvl_ok tr1 ->
  (forall l, In l c -> l <> 0) -> NoDup c ->
  Inv ((nid, c) :: K) (M.add nid c d) (Pos.succ nid) (backjump tr1 bj) bj.
Proof.
  intros K d nid tr1 c bj Hwf Hinc Hfr Hok Hlo Hnz Hnd.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
  - intros i0 c0 [H|H]; [injection H as <- <-; split; assumption|exact (Hwf i0 c0 H)].
  - intros i0 c0 [H|H].
    + injection H as <- <-. apply M.gss.
    + exact (inc_mono K d _ Hinc (mono_add d nid c Hfr) i0 c0 H).
  - apply fresh_add; [exact (fresh_weak d nid _ Hfr (Pos.lt_le_incl _ _ (Pos.lt_succ_diag_r nid)))|apply Pos.lt_succ_diag_r].
  - exact (trail_ok_mono K ((nid, c) :: K) _ (fun x Hx => or_intror Hx) (backjump_trail_ok K tr1 bj Hok)).
  - exact (backjump_lvl_ok tr1 bj Hlo).
  - exact (backjump_le tr1 bj Hlo).
Qed.

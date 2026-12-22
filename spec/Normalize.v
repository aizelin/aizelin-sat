(** Normalisation des clauses de la formule avant le CDCL : suppression des doublons de littéraux.
    Une clause sans doublon est conservée telle quelle, tautologie comprise ([[1;-1]]). Une clause modifiée est
    écartée si elle est tautologique ([[1;1;-1]]) ; sinon elle est ajoutée à la preuve par un pas RUP d'un seul
    indice (la clause d'origine), de sorte que le vérificateur la connaît.
    Ce module établit les hypothèses initiales de l'invariant [Inv] de la boucle :
    la base [d1] obtenue en exécutant les pas contient les clauses normalisées, l'identifiant libre est neuf,
    et les clauses sont sans littéral nul ni doublon. *)
From Stdlib Require Import ZArith List PArith FMapPositive Bool Lia.
From AizelinSAT Require Import Lrat Dpll Analyze Trace.
Import ListNotations.
Open Scope Z_scope.

Definition taut (c : clause) : bool := existsb (fun x => existsb (Z.eqb (- x)) c) c.

Lemma taut_false : forall c, taut c = false -> forall x, In x c -> ~ In (- x) c.
Proof.
  intros c H x Hx Hn.
  assert (Ht : taut c = true).
  { unfold taut. apply existsb_exists. exists x. split; [exact Hx|].
    apply existsb_exists. exists (- x). split; [exact Hn|]. apply Z.eqb_refl. }
  rewrite H in Ht. discriminate.
Qed.

Lemma taut_true : forall c, taut c = true -> exists x, In x c /\ In (- x) c.
Proof.
  intros c H. unfold taut in H. apply existsb_exists in H. destruct H as [x [Hx H]].
  apply existsb_exists in H. destruct H as [y [Hy H]]. apply Z.eqb_eq in H.
  exists x. split; [exact Hx|]. rewrite H. exact Hy.
Qed.

Lemma taut_sat : forall c, taut c = true -> (forall l, In l c -> l <> 0) -> forall v, sat_clause v c.
Proof.
  intros c Ht Hnz v. destruct (taut_true c Ht) as [x [Hx Hnx]].
  pose proof (eval_neg v x (Hnz x Hx)) as He.
  destruct (eval_lit v x) eqn:E.
  - exists x. split; [exact Hx|exact E].
  - exists (- x). split; [exact Hnx|]. rewrite He. try rewrite E. reflexivity.
Qed.

(** Préservation sémantique de la suppression des doublons. *)
Lemma nd_in : forall c x, In x (nodup Z.eq_dec c) <-> In x c.
Proof. intros c x. exact (nodup_In _ _ _). Qed.

Lemma nodup_sat : forall v c, sat_clause v (nodup Z.eq_dec c) <-> sat_clause v c.
Proof.
  intros v c. unfold sat_clause. split; intros [l [H1 H2]]; exists l; split; try exact H2.
  - exact (proj1 (nd_in _ _) H1).
  - exact (proj2 (nd_in _ _) H1).
Qed.

(** Un pas RUP à un indice suffit : la clause d'origine se réduit à vide sous la négation de la clause normalisée. *)
Lemma norm_reduce : forall c,
  (forall l, In l c -> l <> 0) -> taut (nodup Z.eq_dec c) = false ->
  reduce (map Z.opp (nodup Z.eq_dec c)) c = Some [].
Proof.
  intros c Hnz Ht. apply reduce_nil_intro. intros x Hx.
  assert (Hx' : In x (nodup Z.eq_dec c)) by exact (proj2 (nd_in _ _) Hx).
  refine (conj (Hnz x Hx) (conj _ _)).
  - exact (in_map Z.opp _ _ Hx').
  - intro Hm. apply in_map_iff in Hm. destruct Hm as [y [Hy Hyin]].
    assert (Hyx : y = - x) by lia. rewrite Hyx in Hyin.
    exact (taut_false _ Ht x Hx' Hyin).
Qed.

Fixpoint normalize (fi : indexed) (nid : positive) : indexed * list step * positive :=
  match fi with
  | [] => ([], [], nid)
  | (i, c) :: fi' =>
      let c' := nodup Z.eq_dec c in
      if list_eq_dec Z.eq_dec c' c then
        match normalize fi' nid with (K, st, n) => ((i, c) :: K, st, n) end
      else if taut c' then normalize fi' nid
      else match normalize fi' (Pos.succ nid) with
           | (K, st, n) => ((nid, c') :: K, Add nid c' [i] :: st, n)
           end
  end.

Lemma normalize_spec : forall fi nid d, wf_fi fi -> inc fi d -> fresh d nid ->
  forall K st n, normalize fi nid = (K, st, n) ->
  exists d1, exec d st = Some d1 /\ mono d d1 /\ inc K d1 /\ fresh d1 n /\ cl_wf K /\ (nid <= n)%positive.
Proof.
  induction fi as [|[i c] fi IH]; intros nid d Hwf Hinc Hfr K st n H.
  - simpl in H. injection H as <- <- <-.
    exists d. refine (conj eq_refl (conj (fun i c H => H) (conj _ (conj Hfr (conj _ (Pos.le_refl _)))))).
    + intros j c H. contradiction.
    + intros j c H. contradiction.
  - assert (Hwf' : wf_fi fi) by (intros j c0 l Hin Hl; exact (Hwf j c0 l (or_intror Hin) Hl)).
    assert (Hinc' : inc fi d) by (intros j c0 Hin; exact (Hinc j c0 (or_intror Hin))).
    assert (Hnzc : forall l, In l c -> l <> 0) by (intros l Hl; exact (Hwf i c l (or_introl eq_refl) Hl)).
    simpl in H.
    destruct (list_eq_dec Z.eq_dec (nodup Z.eq_dec c) c) as [Heq|Hne].
    + destruct (normalize fi nid) as [[K' st'] n'] eqn:E. injection H as <- <- <-.
      destruct (IH nid d Hwf' Hinc' Hfr K' st' n' E) as [d1 [He [Hm [Hi [Hf [Hw Hle]]]]]].
      exists d1. refine (conj He (conj Hm (conj _ (conj Hf (conj _ Hle))))).
      * intros j c0 [Hc|Hc]; [injection Hc as <- <-; exact (Hm _ _ (Hinc _ _ (or_introl eq_refl)))|exact (Hi j c0 Hc)].
      * intros j c0 [Hc|Hc]; [injection Hc as <- <-; split; [exact Hnzc|rewrite <- Heq; apply NoDup_nodup]|exact (Hw j c0 Hc)].
    + destruct (taut (nodup Z.eq_dec c)) eqn:Et.
      * exact (IH nid d Hwf' Hinc' Hfr K st n H).
      * destruct (normalize fi (Pos.succ nid)) as [[K' st'] n'] eqn:E. injection H as <- <- <-.
        set (c' := nodup Z.eq_dec c) in *.
        assert (Hnz' : forall l, In l c' -> l <> 0) by (intros l Hl; apply Hnzc; exact (proj1 (nd_in _ _) Hl)).
        assert (Hfind : M.find i d = Some c) by exact (Hinc i c (or_introl eq_refl)).
        assert (Hadd : add_ok d nid c' [i] = true).
        { apply add_ok_intro; [exact (Hnz_of _ Hnz')|exact (fresh_none d nid Hfr)|].
          assert (Hr : reduce (map Z.opp c') c = Some []) by exact (norm_reduce c Hnzc Et).
          cbn [rup]. rewrite Hfind, Hr. reflexivity. }
        assert (Hm0 : mono d (M.add nid c' d)) by exact (mono_add d nid c' Hfr).
        assert (Hfr' : fresh (M.add nid c' d) (Pos.succ nid)).
        { apply fresh_add; [exact (fresh_weak d nid _ Hfr (Pos.lt_le_incl _ _ (Pos.lt_succ_diag_r nid)))|apply Pos.lt_succ_diag_r]. }
        destruct (IH (Pos.succ nid) (M.add nid c' d) Hwf' (inc_mono _ _ _ Hinc' Hm0) Hfr' K' st' n' E)
          as [d1 [He [Hm [Hi [Hf [Hw Hle]]]]]].
        exists d1. refine (conj _ (conj (mono_trans _ _ _ Hm0 Hm) (conj _ (conj Hf (conj _ _))))).
        -- simpl. rewrite Hadd. exact He.
        -- intros j c0 [Hc|Hc]; [injection Hc as <- <-; exact (Hm _ _ (M.gss _ _ _))|exact (Hi j c0 Hc)].
        -- intros j c0 [Hc|Hc]; [injection Hc as <- <-; split; [exact Hnz'|apply NoDup_nodup]|exact (Hw j c0 Hc)].
        -- lia.
Qed.

(** Équisatisfiabilité (équivalence même) des clauses : toute valuation satisfait la formule d'origine ssi elle
    satisfait les clauses normalisées. *)
Lemma normalize_sat : forall fi nid, wf_fi fi -> forall K st n, normalize fi nid = (K, st, n) ->
  forall v, (forall ic, In ic K -> sat_clause v (snd ic)) <-> (forall ic, In ic fi -> sat_clause v (snd ic)).
Proof.
  induction fi as [|[i c] fi IH]; intros nid Hwf K st n H v.
  - simpl in H. injection H as <- <- <-. split; intros Hs ic Hic; contradiction.
  - assert (Hwf' : wf_fi fi) by (intros j c0 l Hin Hl; exact (Hwf j c0 l (or_intror Hin) Hl)).
    assert (Hnzc : forall l, In l c -> l <> 0) by (intros l Hl; exact (Hwf i c l (or_introl eq_refl) Hl)).
    simpl in H.
    destruct (list_eq_dec Z.eq_dec (nodup Z.eq_dec c) c) as [Heq|Hne].
    + destruct (normalize fi nid) as [[K' st'] n'] eqn:E. injection H as <- <- <-.
      pose proof (IH nid Hwf' K' st' n' E v) as Hiff.
      split; intros Hs ic Hic.
      * destruct Hic as [<-|Hic]; [exact (Hs (i, c) (or_introl eq_refl))|].
        exact (proj1 Hiff (fun ic0 H0 => Hs ic0 (or_intror H0)) ic Hic).
      * destruct Hic as [<-|Hic]; [exact (Hs (i, c) (or_introl eq_refl))|].
        exact (proj2 Hiff (fun ic0 H0 => Hs ic0 (or_intror H0)) ic Hic).
    + destruct (taut (nodup Z.eq_dec c)) eqn:Et.
      * pose proof (IH nid Hwf' K st n H v) as Hiff.
        assert (Hsc : sat_clause v c).
        { apply nodup_sat. apply taut_sat; [exact Et|]. intros l Hl. apply Hnzc. exact (proj1 (nd_in _ _) Hl). }
        split; intros Hs ic Hic.
        -- destruct Hic as [<-|Hic]; [exact Hsc|exact (proj1 Hiff Hs ic Hic)].
        -- exact (proj2 Hiff (fun ic0 H0 => Hs ic0 (or_intror H0)) ic Hic).
      * destruct (normalize fi (Pos.succ nid)) as [[K' st'] n'] eqn:E. injection H as <- <- <-.
        pose proof (IH (Pos.succ nid) Hwf' K' st' n' E v) as Hiff.
        split; intros Hs ic Hic.
        -- destruct Hic as [<-|Hic].
           ++ apply nodup_sat. exact (Hs (nid, nodup Z.eq_dec c) (or_introl eq_refl)).
           ++ exact (proj1 Hiff (fun ic0 H0 => Hs ic0 (or_intror H0)) ic Hic).
        -- destruct Hic as [<-|Hic].
           ++ exact (proj2 (nodup_sat v c) (Hs (i, c) (or_introl eq_refl))).
           ++ exact (proj2 Hiff (fun ic0 H0 => Hs ic0 (or_intror H0)) ic Hic).
Qed.

Print Assumptions normalize_spec.
Print Assumptions normalize_sat.

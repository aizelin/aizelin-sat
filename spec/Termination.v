(** Terminaison du CDCL : avec un carburant d'au moins [cdcl_bound f] = 2^(N+2), où N est le nombre de variables,
    [solve_cdcl] répond [Sat] ou [Unsat] sur toute formule sans littéral 0 ([solve_cdcl_complete]).
    Mesure : la trace, lue depuis le bas, est un mot sur {décision, propagation} ; [rank] est son rang dans l'ordre
    préfixe des mots de longueur au plus N. Chaque pas augmente ce rang (un conflit, avec la propagation de la
    clause apprise qui le suit, compte pour deux pas). *)
From Stdlib Require Import ZArith List PArith FMapPositive Bool Lia.
From AizelinSAT Require Import Lrat Dpll Analyze Trace Normalize Cdcl.
Import ListNotations.
Open Scope Z_scope.

(** * Borne et mesure *)

Definition vars (f : cnf) : list Z := nodup Z.eq_dec (map Z.abs (concat f)).
Definition cdcl_bound (f : cnf) : nat := Nat.pow 2 (length (vars f) + 2).

(** Niveau de la tête de trace (0 si vide). *)
Definition top_lvl (tr : trail) : nat := match tr with [] => 0%nat | e :: _ => e_lvl e end.

(** Une décision ouvre le niveau suivant, une propagation reste au niveau courant. *)
Fixpoint tight (tr : trail) : Prop :=
  match tr with
  | [] => True
  | e :: t => tight t /\ e_lvl e = match e_rsn e with None => S (top_lvl t) | Some _ => top_lvl t end
  end.

(** Rang préfixe : une décision vaut 1, une propagation à la profondeur p saute le sous-arbre de la décision. *)
Fixpoint rank (N : nat) (tr : trail) : nat :=
  match tr with
  | [] => 0%nat
  | e :: t => (rank N t + match e_rsn e with None => 1 | Some _ => 2 ^ (N - length t) end)%nat
  end.

Lemma pow2_pos : forall n, (1 <= 2 ^ n)%nat.
Proof. induction n as [|n IH]; simpl; lia. Qed.

Lemma tight_app : forall pre s, tight (pre ++ s) -> tight s.
Proof. induction pre as [|e pre IH]; intros s H; [exact H|]. exact (IH s (proj1 H)). Qed.

Lemma rank_ub : forall N pre s, (length (pre ++ s) <= N)%nat ->
  (rank N (pre ++ s) + 2 ^ (S N - length (pre ++ s)) <= rank N s + 2 ^ (S N - length s))%nat.
Proof.
  intros N pre s. induction pre as [|e pre IH]; intros H; [apply Nat.le_refl|].
  cbn [app length] in *. cbn [rank].
  assert (Hl : (length (pre ++ s) <= N)%nat) by lia.
  specialize (IH Hl).
  replace (S N - S (length (pre ++ s)))%nat with (N - length (pre ++ s))%nat by lia.
  replace (S N - length (pre ++ s))%nat with (S (N - length (pre ++ s))) in IH by lia.
  cbn [Nat.pow] in IH.
  pose proof (pow2_pos (N - length (pre ++ s))) as Hp.
  destruct (e_rsn e); lia.
Qed.

Lemma rank_max : forall N tr, (length tr <= N)%nat -> (rank N tr + 2 <= 2 ^ S N)%nat.
Proof.
  intros N tr H. pose proof (rank_ub N tr [] ) as Hu. rewrite app_nil_r in Hu.
  specialize (Hu H). cbn [rank length] in Hu. rewrite Nat.sub_0_r, Nat.add_0_l in Hu.
  replace (S N - length tr)%nat with (S (N - length tr)) in Hu by lia.
  cbn [Nat.pow] in Hu |- *. pose proof (pow2_pos (N - length tr)). lia.
Qed.

(** * Variables *)

Definition vin (V : list Z) (c : list Z) : Prop := forall l, In l c -> In (Z.abs l) V.

Lemma trail_ok_nodup_abs : forall K tr, trail_ok K tr -> NoDup (map Z.abs (assign tr)).
Proof.
  intros K tr. induction tr as [|e t IH]; intros H; [constructor|].
  destruct H as [Ht [[_ [Hn Hnn]] _]]. rewrite assign_cons. cbn [map]. constructor; [|exact (IH Ht)].
  intros Hin. apply in_map_iff in Hin as [y [Hy Hin]].
  assert (Hcase : y = e_lit e \/ y = - e_lit e) by lia.
  destruct Hcase as [->| ->]; [exact (Hn Hin)|exact (Hnn Hin)].
Qed.

Lemma trail_length : forall V K tr, trail_ok K tr -> vin V (assign tr) -> (length tr <= length V)%nat.
Proof.
  intros V K tr Hok Hv.
  replace (length tr) with (length (map Z.abs (assign tr))) by (unfold assign; rewrite !length_map; reflexivity).
  apply NoDup_incl_length; [exact (trail_ok_nodup_abs K tr Hok)|].
  intros x Hx. apply in_map_iff in Hx as [y [<- Hy]]. exact (Hv y Hy).
Qed.

Lemma scan_branch_in : forall a fi bc l, scan a fi bc = SBranch l ->
  bc = Some l \/ exists i c, In (i, c) fi /\ In l c.
Proof.
  intros a fi. induction fi as [|[i c] fi IH]; intros bc l H; cbn [scan] in H.
  - destruct bc as [l0|]; [injection H as <-; left; reflexivity|discriminate].
  - assert (Hrec : forall bc', scan a fi bc' = SBranch l ->
              bc' = Some l \/ exists i0 c0, In (i0, c0) ((i, c) :: fi) /\ In l c0).
    { intros bc' H'. destruct (IH bc' l H') as [Hb|[i0 [c0 [Hin Hl]]]]; [left; exact Hb|].
      right. exists i0, c0. split; [right; exact Hin|exact Hl]. }
    destruct (reduce a c) as [[|l0 [|l1 r]]|] eqn:Er; try discriminate.
    + destruct (Hrec _ H) as [Hb|Hr]; [|right; exact Hr].
      destruct bc as [b|]; [left; exact Hb|]. cbn [upd] in Hb. injection Hb as ->.
      right. exists i, c. split; [left; reflexivity|].
      exact (reduce_in a c _ Er l (or_introl eq_refl)).
    + exact (Hrec _ H).
Qed.

(** * Retour arrière *)

Lemma backjump_split : forall tr bj, exists pre, tr = pre ++ backjump tr bj /\
  (forall e, In e pre -> (bj < e_lvl e)%nat).
Proof.
  induction tr as [|e0 t IH]; intros bj; [exists []; split; [reflexivity|intros e []]|].
  cbn [backjump]. destruct (Nat.ltb bj (e_lvl e0)) eqn:Hlt.
  - apply Nat.ltb_lt in Hlt. destruct (IH bj) as [pre [He Hp]]. exists (e0 :: pre). split.
    + cbn [app]. rewrite <- He. reflexivity.
    + intros e [<-|H]; [exact Hlt|exact (Hp e H)].
  - exists []. split; [reflexivity|intros e []].
Qed.

Lemma backjump_tight : forall tr bj, tight tr -> tight (backjump tr bj).
Proof.
  intros tr bj H. destruct (backjump_split tr bj) as [pre [He _]].
  rewrite He in H. exact (tight_app _ _ H).
Qed.

Lemma top_max : forall tr e, lvl_ok tr -> In e tr -> (e_lvl e <= top_lvl tr)%nat.
Proof.
  intros [|e0 t] e Hok Hin; [destruct Hin|]. destruct Hok as [_ [Hge _]].
  destruct Hin as [<-|Hin]; [apply Nat.le_refl|exact (Hge e Hin)].
Qed.

Lemma top_le : forall tr L, lv_le tr L -> (top_lvl tr <= L)%nat.
Proof. intros [|e t] L H; [apply Nat.le_0_l|exact (H e (or_introl eq_refl))]. Qed.

(** Retirer au moins une décision puis propager augmente le rang. *)
Lemma rank_jump : forall N pre tr bj, pre <> [] -> tight (pre ++ tr) -> (length (pre ++ tr) <= N)%nat ->
  (top_lvl tr <= bj)%nat -> (forall e, In e pre -> (bj < e_lvl e)%nat) ->
  (rank N (pre ++ tr) + 1 <= rank N tr + 2 ^ (N - length tr))%nat.
Proof.
  intros N pre tr bj Hne Ht Hlen Htop Hpre.
  destruct (exists_last Hne) as [pre' [d0 ->]].
  rewrite <- app_assoc in Ht, Hlen |- *. cbn [app] in Ht, Hlen |- *.
  pose proof (tight_app _ _ Ht) as [_ Hd].
  assert (Hlt : (bj < e_lvl d0)%nat) by (apply Hpre, in_or_app; right; left; reflexivity).
  assert (Hdec : e_rsn d0 = None) by (destruct (e_rsn d0); [lia|reflexivity]).
  pose proof (rank_ub N pre' (d0 :: tr) Hlen) as Hu.
  cbn [rank length] in Hu. rewrite Hdec in Hu.
  replace (S N - S (length tr))%nat with (N - length tr)%nat in Hu by lia.
  replace (S N - length (pre' ++ d0 :: tr))%nat with (S (N - length (pre' ++ d0 :: tr))) in Hu by lia.
  cbn [Nat.pow] in Hu. pose proof (pow2_pos (N - length (pre' ++ d0 :: tr))). lia.
Qed.

(** * La clause apprise est unitaire après le retour arrière *)

Lemma learned_unit : forall K d tr1 L i cc c hs,
  cl_wf K -> inc K d -> trail_ok K tr1 -> lvl_ok tr1 -> lv_le tr1 L ->
  In (i, cc) K -> reduce (assign tr1) cc = Some [] -> (0 < L)%nat ->
  learn d tr1 L i = Some (c, hs) ->
  let bj := bj_level tr1 L c in
  let tr2 := backjump tr1 bj in
  (forall m, In m c -> In m cc \/ In (- m) (assign tr1)) /\
  (bj < L)%nat /\ top_lvl tr2 = bj /\
  exists u, reduce (assign tr2) c = Some [u] /\ okb (assign tr2) u /\ In u c /\ In (- u) (assign tr1).
Proof.
  intros K d tr1 L i cc c hs Hwf Hinc Hok Hlo Hle Hin Hred HL Hlearn bj tr2.
  unfold learn in Hlearn. rewrite (Hinc i cc Hin) in Hlearn.
  destruct (analyze d tr1 L tr1 cc []) as [[c0 hs0]|] eqn:Ha; [|discriminate].
  injection Hlearn as -> _.
  destruct (Hwf i cc Hin) as [Hnz0 Hnd0].
  pose proof (trail_ok_cons_ K tr1 Hok) as Hcons.
  pose proof (trail_ok_nodup K tr1 Hok) as Hnd1.
  pose proof (reduce_nil_dec _ _ Hred) as Hfal.
  assert (Hcur : forall m, In m cc -> m <> 0 /\ In (- m) (assign tr1)).
  { intros m Hm. split; [exact (Hnz0 m Hm)|exact (falsified_in _ _ (Hfal m Hm))]. }
  destruct (analyze_spec K d tr1 Hwf Hinc Hcons tr1 (fun e H => H) Hok L cc [] c hs0 Hcur Hnd0 Ha)
    as [Hnz [Hnd [Hsub _]]].
  assert (Hfalse : forall m, In m c -> In (- m) (assign tr1)).
  { intros m Hm. destruct (Hsub m Hm) as [H|H]; [exact (proj2 (Hcur m H))|exact H]. }
  assert (Hnot : forall m, In m c -> ~ In m (assign tr1)).
  { intros m Hm H. exact (Hcons m H (Hfalse m Hm)). }
  pose proof (analyze_uip _ _ _ _ _ _ _ _ Ha) as Huip. unfold count_lvl in Huip.
  destruct (filter (fun l => Nat.eqb (lvl_of tr1 l) L) c) as [|u [|u' r]] eqn:Ef; try discriminate.
  assert (Hu : In u c /\ lvl_of tr1 u = L).
  { assert (H : In u (filter (fun l => Nat.eqb (lvl_of tr1 l) L) c)) by (rewrite Ef; left; reflexivity).
    apply filter_In in H as [H1 H2]. split; [exact H1|apply Nat.eqb_eq; exact H2]. }
  destruct Hu as [Huc HuL].
  assert (Hmax : forall m, (lvl_of tr1 m <= L)%nat).
  { intros m. unfold lvl_of. destruct (find (fun e => Z.eqb (e_lit e) (- m)) tr1) as [e|] eqn:E; [|lia].
    apply find_some in E. exact (Hle e (proj1 E)). }
  assert (Hothers : forall m, In m c -> m <> u ->
            In m (filter (fun l => negb (Nat.eqb (lvl_of tr1 l) L)) c)).
  { intros m Hm Hne. apply filter_In. split; [exact Hm|]. apply negb_true_iff, Nat.eqb_neq. intros HmL.
    assert (H : In m (filter (fun l => Nat.eqb (lvl_of tr1 l) L) c)).
    { apply filter_In. split; [exact Hm|apply Nat.eqb_eq; exact HmL]. }
    rewrite Ef in H. destruct H as [H|[]]. exact (Hne (eq_sym H)). }
  assert (Hbj : bj = 0%nat \/ exists m, In m c /\ lvl_of tr1 m <> L /\ bj = lvl_of tr1 m).
  { unfold bj, bj_level.
    destruct (fm_cases (map (lvl_of tr1) (filter (fun l => negb (Nat.eqb (lvl_of tr1 l) L)) c)) 0%nat)
      as [E|[x [Hx E]]]; [left; exact E|right].
    apply in_map_iff in Hx as [m [Hm Hmin]]. apply filter_In in Hmin as [Hmc Hne].
    apply negb_true_iff, Nat.eqb_neq in Hne. exists m. rewrite E. auto. }
  assert (HbjL : (bj < L)%nat).
  { destruct Hbj as [->|[m [_ [Hne ->]]]]; [exact HL|]. pose proof (Hmax m). lia. }
  assert (Htop : top_lvl tr2 = bj).
  { apply Nat.le_antisymm; [exact (top_le _ _ (backjump_le tr1 bj Hlo))|].
    destruct Hbj as [->|[m [Hm [_ E]]]]; [apply Nat.le_0_l|].
    destruct (lvl_of_assign tr1 tr1 m Hnd1 (fun e H => H) (Hfalse m Hm)) as [e [He Hlv]].
    rewrite E, Hlv. apply (top_max tr2 e (backjump_lvl_ok tr1 bj Hlo)).
    apply (backjump_keep tr1 bj e Hlo He). lia. }
  assert (Hback : forall l, In l (assign tr2) -> In l (assign tr1)).
  { intros l H. unfold assign in *. apply in_map_iff in H as [e [He Hine]]. apply in_map_iff.
    exists e. split; [exact He|exact (backjump_sub tr1 bj e Hine)]. }
  assert (Hun : ~ In u (assign tr2)) by (intro H; exact (Hnot u Huc (Hback _ H))).
  assert (Hunn : ~ In (- u) (assign tr2)).
  { intro H. unfold assign in H. apply in_map_iff in H as [e [He Hine]].
    pose proof (backjump_le tr1 bj Hlo e Hine) as Hlv.
    pose proof (lvl_of_in tr1 e Hnd1 (backjump_sub tr1 bj e Hine)) as Hl.
    rewrite He, Z.opp_involutive in Hl. lia. }
  assert (Hred2 : reduce (assign tr2) c = Some [u]).
  { apply reduce_unit_intro; [exact Hnd|exact Hnz|exact Huc|exact Hun|exact Hunn|].
    intros m Hm Hne. split; [|intro H; exact (Hnot m Hm (Hback _ H))].
    assert (Hlm : (lvl_of tr1 m <= bj)%nat).
    { apply fm_ge_in, in_map, Hothers; assumption. }
    pose proof (Hfalse m Hm) as Hf. unfold assign in Hf. apply in_map_iff in Hf as [e [He Hine]].
    pose proof (lvl_of_in tr1 e Hnd1 Hine) as Hl. rewrite He, Z.opp_involutive in Hl.
    unfold assign. apply in_map_iff. exists e. split; [exact He|].
    apply (backjump_keep tr1 bj e Hlo Hine). lia. }
  split; [exact Hsub|]. split; [exact HbjL|]. split; [exact Htop|].
  exists u. split; [exact Hred2|]. split; [|split; [exact Huc|exact (Hfalse u Huc)]].
  exact (conj (Hnz u Huc) (conj Hun Hunn)).
Qed.

(** * Invariant *)

Definition TInv (V : list Z) (K0 K : indexed) (d : db) (nid : positive) (tr : trail) (lv : nat) : Prop :=
  Inv K d nid tr lv /\ tight tr /\ lv = top_lvl tr /\ (forall i c, In (i, c) K -> vin V c) /\
  vin V (assign tr) /\ incl K0 K.

Lemma vin_cons : forall V e tr, In (Z.abs (e_lit e)) V -> vin V (assign tr) -> vin V (assign (e :: tr)).
Proof. intros V e tr He H l [<-|Hl]; [exact He|exact (H l Hl)]. Qed.

Lemma tinv_unit : forall V K0 K d nid tr lv i l c, TInv V K0 K d nid tr lv -> In (i, c) K ->
  reduce (assign tr) c = Some [l] -> okb (assign tr) l -> TInv V K0 K d nid ((l, lv, Some i) :: tr) lv.
Proof.
  intros V K0 K d nid tr lv i l c [HI [Ht [Hlv [HK [Hv Hincl]]]]] Hin Hred Hokb.
  split; [exact (inv_unit K d nid tr lv i l c HI Hin Hred Hokb)|].
  split; [exact (conj Ht Hlv)|]. split; [reflexivity|]. split; [exact HK|]. split; [|exact Hincl].
  apply vin_cons; [|exact Hv]. exact (HK i c Hin l (reduce_in _ _ _ Hred l (or_introl eq_refl))).
Qed.

Lemma tinv_branch : forall V K0 K d nid tr lv l, TInv V K0 K d nid tr lv -> okb (assign tr) l ->
  In (Z.abs l) V -> TInv V K0 K d nid ((l, S lv, None) :: tr) (S lv).
Proof.
  intros V K0 K d nid tr lv l [HI [Ht [Hlv [HK [Hv Hincl]]]]] Hokb Hl.
  split; [exact (inv_branch K d nid tr lv l HI Hokb)|].
  split; [refine (conj Ht _); cbn; rewrite Hlv; reflexivity|].
  split; [reflexivity|]. split; [exact HK|]. split; [|exact Hincl].
  apply vin_cons; [exact Hl|exact Hv].
Qed.

(** Conflit au-dessus du niveau 0 : l'apprentissage est accepté et le pas suivant propage la clause apprise. *)
Lemma tinv_learn : forall V K0 K d nid tr lv i cc,
  TInv V K0 K d nid tr lv -> In (i, cc) K -> reduce (assign tr) cc = Some [] ->
  clause_lvl tr cc <> 0%nat ->
  let L := clause_lvl tr cc in
  exists c hs u,
    learn d (backjump tr L) L i = Some (c, hs) /\ add_ok d nid c hs = true /\
    let bj := bj_level (backjump tr L) L c in
    let tr2 := backjump (backjump tr L) bj in
    let K' := (nid, c) :: K in
    let d' := M.add nid c d in
    scan (assign tr2) K' None = SUnit nid u /\
    TInv V K0 K' d' (Pos.succ nid) ((u, bj, Some nid) :: tr2) bj /\
    (rank (length V) tr + 1 <= rank (length V) ((u, bj, Some nid) :: tr2))%nat.
Proof.
  intros V K0 K d nid tr lv i cc HT Hin Hred HL L.
  destruct HT as [[Hwf [Hinc [Hfr [Hok [Hlo Hle]]]]] [Ht [Hlv [HK [Hv Hincl]]]]].
  destruct (Hwf i cc Hin) as [Hnz0 Hnd0].
  destruct (conflict_prep K tr cc Hok Hlo Hred Hnz0 L eq_refl) as [Hred1 Hcnt].
  assert (HLpos : (0 < L)%nat) by (unfold L; lia).
  pose proof (backjump_trail_ok K tr L Hok) as Hok1.
  pose proof (backjump_lvl_ok tr L Hlo) as Hlo1.
  pose proof (backjump_le tr L Hlo) as Hle1.
  destruct (learn_never_refused K d nid _ L i cc Hwf Hinc Hfr Hok1 Hlo1 Hle1 Hin Hred1 (Hcnt HLpos))
    as [c [hs [Hl [Hadd [Hnzc Hndc]]]]].
  destruct (learned_unit K d _ L i cc c hs Hwf Hinc Hok1 Hlo1 Hle1 Hin Hred1 HLpos Hl)
    as [Hsub [HbjL [Htop [u [Hred2 [Hokb [Huc Hu1]]]]]]].
  exists c, hs, u. split; [exact Hl|]. split; [exact Hadd|]. intros bj tr2 K' d'.
  fold bj in HbjL, Htop, Hred2, Hokb. fold tr2 in Htop, Hred2, Hokb.
  assert (Hv1 : vin V (assign (backjump tr L))).
  { intros l H. unfold assign in H. apply in_map_iff in H as [e [He Hine]]. apply Hv.
    unfold assign. apply in_map_iff. exists e. split; [exact He|exact (backjump_sub _ _ _ Hine)]. }
  assert (Hv2 : vin V (assign tr2)).
  { intros l H. unfold assign in H. apply in_map_iff in H as [e [He Hine]]. apply Hv1.
    unfold assign. apply in_map_iff. exists e. split; [exact He|exact (backjump_sub _ _ _ Hine)]. }
  assert (Hvc : vin V c).
  { intros m Hm. destruct (Hsub m Hm) as [H|H]; [exact (HK i cc Hin m H)|].
    rewrite <- Z.abs_opp. exact (Hv1 _ H). }
  assert (Hscan : scan (assign tr2) K' None = SUnit nid u).
  { unfold K'. cbn [scan]. rewrite Hred2. reflexivity. }
  assert (HI2 : Inv K' d' (Pos.succ nid) tr2 bj).
  { exact (inv_learn K d nid _ c bj Hwf Hinc Hfr Hok1 Hlo1 Hnzc Hndc). }
  assert (Ht2 : tight tr2) by (apply backjump_tight, backjump_tight, Ht).
  assert (HT2 : TInv V K0 K' d' (Pos.succ nid) tr2 bj).
  { split; [exact HI2|]. split; [exact Ht2|]. split; [symmetry; exact Htop|]. split.
    - intros i0 c0 [H|H]; [injection H as <- <-; exact Hvc|exact (HK i0 c0 H)].
    - split; [exact Hv2|]. intros x Hx. right. exact (Hincl x Hx). }
  split; [exact Hscan|]. split.
  { exact (tinv_unit V K0 K' d' (Pos.succ nid) tr2 bj nid u c HT2 (or_introl eq_refl) Hred2 Hokb). }
  destruct (backjump_split tr L) as [pre1 [He1 Hp1]].
  destruct (backjump_split (backjump tr L) bj) as [pre2 [He2 Hp2]]. fold tr2 in He2.
  assert (He : tr = (pre1 ++ pre2) ++ tr2) by (rewrite <- app_assoc, <- He2; exact He1).
  assert (Hne : pre1 ++ pre2 <> []).
  { intros E. apply app_eq_nil in E as [_ E]. rewrite E in He2. cbn [app] in He2.
    rewrite He2 in Hu1. exact (proj2 (proj2 Hokb) Hu1). }
  assert (Hp : forall e, In e (pre1 ++ pre2) -> (bj < e_lvl e)%nat).
  { intros e H. apply in_app_or in H as [H|H]; [|exact (Hp2 e H)].
    pose proof (Hp1 e H). lia. }
  pose proof (trail_length V K tr Hok Hv) as Hlen.
  cbn [rank e_rsn snd]. clear He1 He2.
  rewrite He in Ht, Hlen |- * at 1.
  exact (rank_jump (length V) _ _ bj Hne Ht Hlen (Nat.eq_le_incl _ _ Htop) Hp).
Qed.

(** * La boucle n'épuise pas le carburant *)

Theorem cdcl_no_fuel : forall V K0 fuel K d nid acc tr lv,
  TInv V K0 K d nid tr lv -> (2 * (2 ^ S (length V) - rank (length V) tr) <= fuel)%nat ->
  cdcl fuel K d nid acc tr lv <> CFuel.
Proof.
  intros V K0 fuel. induction fuel as [fuel IH] using lt_wf_ind.
  intros K d nid acc tr lv HT Hf.
  pose proof HT as [[Hwf [Hinc [Hfr [Hok [Hlo Hle]]]]] [_ [_ [HK [Hv _]]]]].
  pose proof (rank_max (length V) tr (trail_length V K tr Hok Hv)) as Hmax.
  assert (Hwfi : wf_fi K) by (intros i c l Hin Hl; exact (proj1 (Hwf i c Hin) l Hl)).
  pose proof (scan_spec K (assign tr) None Hwfi (fun l0 H => ltac:(discriminate))) as Hs.
  destruct fuel as [|[|n]]; [lia|lia|].
  (* un pas qui augmente le rang *)
  assert (Hstep : forall e lv', TInv V K0 K d nid (e :: tr) lv' ->
            cdcl (S n) K d nid acc (e :: tr) lv' <> CFuel).
  { intros e lv' HT'.
    assert (Hr : (rank (length V) tr + 1 <= rank (length V) (e :: tr))%nat).
    { cbn [rank]. destruct (e_rsn e); [pose proof (pow2_pos (length V - length tr)); lia|lia]. }
    apply (IH (S n) (Nat.lt_succ_diag_r _) K d nid acc (e :: tr) lv' HT'). lia. }
  cbn [cdcl]. destruct (scan (assign tr) K None) as [i|i l|l|] eqn:Es.
  - destruct Hs as [cc [Hin Hred]]. rewrite (Hinc i cc Hin).
    destruct (Nat.eqb (clause_lvl tr cc) 0%nat) eqn:EL.
    + destruct (add_ok d nid [] (level0_hints (backjump tr (clause_lvl tr cc)) ++ [i])); discriminate.
    + apply Nat.eqb_neq in EL.
      destruct (tinv_learn V K0 K d nid tr lv i cc HT Hin Hred EL)
        as [c [hs [u [Hl [Hadd [Hscan [HT' Hr]]]]]]].
      rewrite Hl, Hadd. cbn [cdcl]. rewrite Hscan.
      apply (IH n (Nat.lt_lt_succ_r _ _ (Nat.lt_succ_diag_r n)) _ _ _ _ _ _ HT'). lia.
  - destruct Hs as [cc [Hin [Hred Hokb]]].
    exact (Hstep _ _ (tinv_unit V K0 K d nid tr lv i l cc HT Hin Hred Hokb)).
  - apply Hstep. apply tinv_branch; [exact HT|exact Hs|].
    destruct (scan_branch_in _ _ _ _ Es) as [Hb|[i [c [Hin Hl]]]]; [discriminate|].
    exact (HK i c Hin l Hl).
  - discriminate.
Qed.

(** * Une réponse [CSat] satisfait les clauses de départ *)

Lemma cdcl_sat : forall V K0 fuel K d nid acc tr lv a,
  TInv V K0 K d nid tr lv -> cdcl fuel K d nid acc tr lv = CSat a ->
  cons_ a /\ forall i c, In (i, c) K0 -> exists l, In l c /\ In l a.
Proof.
  intros V K0 fuel. induction fuel as [fuel IH] using lt_wf_ind.
  intros K d nid acc tr lv a HT H.
  pose proof HT as [[Hwf [Hinc [Hfr [Hok [Hlo Hle]]]]] [_ [_ [HK [_ Hincl]]]]].
  assert (Hwfi : wf_fi K) by (intros i c l Hin Hl; exact (proj1 (Hwf i c Hin) l Hl)).
  pose proof (scan_spec K (assign tr) None Hwfi (fun l0 H => ltac:(discriminate))) as Hs.
  destruct fuel as [|n]; [discriminate|].
  cbn [cdcl] in H. destruct (scan (assign tr) K None) as [i|i l|l|] eqn:Es.
  - destruct Hs as [cc [Hin Hred]]. rewrite (Hinc i cc Hin) in H.
    destruct (Nat.eqb (clause_lvl tr cc) 0%nat) eqn:EL.
    + destruct (add_ok d nid [] (level0_hints (backjump tr (clause_lvl tr cc)) ++ [i])); discriminate.
    + apply Nat.eqb_neq in EL.
      destruct (tinv_learn V K0 K d nid tr lv i cc HT Hin Hred EL)
        as [c [hs [u [Hl [Hadd [Hscan [HT' _]]]]]]].
      rewrite Hl, Hadd in H. destruct n as [|n]; [discriminate|].
      cbn [cdcl] in H. rewrite Hscan in H.
      exact (IH n (Nat.lt_lt_succ_r _ _ (Nat.lt_succ_diag_r n)) _ _ _ _ _ _ a HT' H).
  - destruct Hs as [cc [Hin [Hred Hokb]]].
    exact (IH n (Nat.lt_succ_diag_r _) _ _ _ _ _ _ a
             (tinv_unit V K0 K d nid tr lv i l cc HT Hin Hred Hokb) H).
  - assert (Hl : In (Z.abs l) V).
    { destruct (scan_branch_in _ _ _ _ Es) as [Hb|[i [c [Hin Hl]]]]; [discriminate|].
      exact (HK i c Hin l Hl). }
    exact (IH n (Nat.lt_succ_diag_r _) _ _ _ _ _ _ a (tinv_branch V K0 K d nid tr lv l HT Hs Hl) H).
  - injection H as <-. split; [exact (trail_ok_cons_ K tr Hok)|].
    intros i c Hin. exact (reduce_none _ _ (proj2 Hs i c (Hincl _ Hin))).
Qed.

(** * Démarrage et théorème final *)

Lemma normalize_sub : forall fi nid K st n, normalize fi nid = (K, st, n) ->
  forall i c, In (i, c) K -> exists j c0, In (j, c0) fi /\ incl c c0.
Proof.
  induction fi as [|[i0 c0] fi IH]; intros nid K st n H i c Hin.
  - cbn in H. injection H as <- _ _. destruct Hin.
  - assert (Hrec : forall nid' K' st' n', normalize fi nid' = (K', st', n') -> In (i, c) K' ->
              exists j c1, In (j, c1) ((i0, c0) :: fi) /\ incl c c1).
    { intros nid' K' st' n' E H'. destruct (IH nid' K' st' n' E i c H') as [j [c1 [H1 H2]]].
      exists j, c1. split; [right; exact H1|exact H2]. }
    assert (Hhead : forall c', incl c' c0 -> c = c' ->
              exists j c1, In (j, c1) ((i0, c0) :: fi) /\ incl c c1).
    { intros c' Hc' ->. exists i0, c0. split; [left; reflexivity|exact Hc']. }
    cbn [normalize] in H.
    destruct (list_eq_dec Z.eq_dec (nodup Z.eq_dec c0) c0) as [_|_].
    + destruct (normalize fi nid) as [[K' st'] n'] eqn:E. injection H as <- _ _.
      destruct Hin as [Hh|Hin]; [|exact (Hrec _ _ _ _ E Hin)].
      injection Hh as _ Hc. apply (Hhead c0); [apply incl_refl|symmetry; exact Hc].
    + destruct (taut (nodup Z.eq_dec c0)).
      * exact (Hrec _ _ _ _ H Hin).
      * destruct (normalize fi (Pos.succ nid)) as [[K' st'] n'] eqn:E. injection H as <- _ _.
        destruct Hin as [Hh|Hin]; [|exact (Hrec _ _ _ _ E Hin)].
        injection Hh as _ Hc. apply (Hhead (nodup Z.eq_dec c0)); [|symmetry; exact Hc].
        intros x Hx. exact (proj1 (nd_in _ _) Hx).
Qed.

Lemma index_in : forall f i j c, In (j, c) (index f i) -> In c f.
Proof.
  induction f as [|a f IH]; intros i j c H; [destruct H|]. destruct H as [H|H].
  - injection H as _ <-. left. reflexivity.
  - right. exact (IH _ _ _ H).
Qed.

Lemma vin_vars : forall f c, In c f -> vin (vars f) c.
Proof.
  intros f c Hc l Hl. unfold vars. apply nodup_In, in_map. apply in_concat. exists c. split; assumption.
Qed.

Theorem solve_cdcl_complete : forall f fuel,
  forallb nonzero_clause f = true -> (cdcl_bound f <= fuel)%nat ->
  (exists v, solve_cdcl f fuel = Sat v) \/ (exists p, solve_cdcl f fuel = Unsat p).
Proof.
  intros f fuel Hnz Hfuel. unfold solve_cdcl. rewrite Hnz.
  pose proof (cdcl_start_no_fail f fuel Hnz) as Hnf. unfold cdcl_start in *.
  destruct (normalize (index f 1%positive) (after f 1%positive)) as [[K0 st] n] eqn:En.
  assert (Hfr0 : fresh (M.empty clause) 1%positive) by (intros i c H; rewrite PositiveMap.gempty in H; discriminate).
  pose proof (wf_fi_index f 1%positive Hnz) as Hwfi.
  destruct (normalize_spec (index f 1%positive) (after f 1%positive) (load f 1%positive (M.empty clause))
              Hwfi (fun i c H => index_inc f 1%positive _ i c H)
              (load_fresh f 1%positive _ Hfr0) K0 st n En)
    as [d1 [He [_ [Hi [Hf [Hw _]]]]]].
  rewrite He in *.
  assert (HT : TInv (vars f) K0 K0 d1 n [] 0%nat).
  { split; [exact (conj Hw (conj Hi (conj Hf (conj I (conj I (fun e H => False_ind _ H))))))|].
    split; [exact I|]. split; [reflexivity|]. split.
    - intros i c Hin. destruct (normalize_sub _ _ _ _ _ En i c Hin) as [j [c0 [Hj Hincl]]].
      intros l Hl. exact (vin_vars f c0 (index_in _ _ _ _ Hj) l (Hincl l Hl)).
    - split; [intros l []|apply incl_refl]. }
  assert (Hnofuel : cdcl fuel K0 d1 n st [] 0%nat <> CFuel).
  { apply (cdcl_no_fuel (vars f) K0 fuel K0 d1 n st [] 0%nat HT). cbn [rank]. rewrite Nat.sub_0_r.
    unfold cdcl_bound in Hfuel. replace (length (vars f) + 2)%nat with (S (S (length (vars f)))) in Hfuel by lia.
    cbn [Nat.pow] in Hfuel |- *. exact Hfuel. }
  destruct (cdcl fuel K0 d1 n st [] 0%nat) as [p|a| |] eqn:E.
  - right. exists p. reflexivity.
  - left. destruct (cdcl_sat _ _ _ _ _ _ _ _ _ a HT E) as [Hcons Hsat].
    assert (Hm : check_model f a = true).
    { unfold check_model. apply forallb_forall. intros c Hc. apply sat_clause_iff.
      destruct (index_of f 1%positive c Hc) as [j Hj].
      refine (proj1 (normalize_sat _ _ Hwfi K0 st n En (val_of a)) _ (j, c) Hj).
      intros [i c0] Hin. destruct (Hsat i c0 Hin) as [l [Hl Hla]].
      exists l. split; [exact Hl|exact (model_lit a l Hcons Hla)]. }
    rewrite Hm. exists (val_of a). reflexivity.
  - exfalso. apply Hnofuel. reflexivity.
  - exfalso. apply Hnf. reflexivity.
Qed.

Print Assumptions cdcl_no_fuel.
Print Assumptions solve_cdcl_complete.

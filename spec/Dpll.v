(** Solveur DPLL (propagation unitaire + décision) qui produit un certificat LRAT.
    Sur une réponse [Unsat p], [lrat_check f p = true] ; sur [Sat v], [v] satisfait [f].
    Preuve : le solveur manipule la même base [db] que le vérificateur ; chaque noeud de l'arbre de décisions
    [D] ajoute la clause [non D] avec pour indices la chaîne de propagation (feuille) ou ses deux fils. *)
From Stdlib Require Import ZArith List PArith FMapPositive Bool Lia.
From AizelinSAT Require Import Lrat.
Import ListNotations.
Open Scope Z_scope.

(** * Exécution partielle des pas (sans exiger la clause vide) *)

Fixpoint exec (d : db) (p : list step) : option db :=
  match p with
  | [] => Some d
  | Add id c hs :: rest => if add_ok d id c hs then exec (M.add id c d) rest else None
  | Del ids :: rest => exec (delete d ids) rest
  end.

Lemma exec_app : forall p q d,
  exec d (p ++ q) = match exec d p with Some d1 => exec d1 q | None => None end.
Proof.
  induction p as [|s p IH]; intros q d; simpl; [reflexivity|].
  destruct s as [id c hs|ids].
  - destruct (add_ok d id c hs); [apply IH|reflexivity].
  - apply IH.
Qed.

Lemma run_exec : forall p d d1 q,
  exec d p = Some d1 -> run d1 q = true -> run d (p ++ q) = true.
Proof.
  induction p as [|s p IH]; intros d d1 q He Hr.
  - simpl in He. injection He as <-. exact Hr.
  - destruct s as [id c hs|ids]; simpl in He.
    + destruct (add_ok d id c hs) eqn:Hok; [|discriminate].
      simpl. rewrite Hok. destruct c as [|z c]; [reflexivity|].
      eapply IH; eauto.
    + simpl. eapply IH; eauto.
Qed.

(** * Données du solveur *)

Definition indexed := list (positive * clause).

(** Clauses de [f] numérotées à partir de [i] (comme [load]). *)
Fixpoint index (f : cnf) (i : positive) : indexed :=
  match f with
  | [] => []
  | c :: f' => (i, c) :: index f' (Pos.succ i)
  end.

(** Premier identifiant libre après le chargement de [f] à partir de [i]. *)
Fixpoint after (f : cnf) (i : positive) : positive :=
  match f with
  | [] => i
  | _ :: f' => after f' (Pos.succ i)
  end.

Inductive scan_res :=
  | SConflict (i : positive)
  | SUnit (i : positive) (l : Z)
  | SBranch (l : Z)
  | SAll.

Definition upd (bc : option Z) (l : Z) : option Z :=
  match bc with None => Some l | Some _ => bc end.

(** Premier conflit ou première clause unitaire ; à défaut un littéral libre d'une clause non satisfaite ;
    à défaut toutes les clauses sont satisfaites. *)
Fixpoint scan (a : list Z) (fi : indexed) (bc : option Z) : scan_res :=
  match fi with
  | [] => match bc with None => SAll | Some l => SBranch l end
  | (i, c) :: rest =>
      match reduce a c with
      | None => scan a rest bc
      | Some [] => SConflict i
      | Some (l :: r) =>
          match r with
          | [] => SUnit i l
          | _ => scan a rest (upd bc l)
          end
      end
  end.

Inductive prop_res :=
  | PConflict (hs : list positive)
  | PBranch (l : Z)
  | PSat (a : list Z)
  | PFail.

(** Propagation unitaire depuis l'affectation [a] ; [hs] = indices de la chaîne RUP. *)
Fixpoint prop (fi : indexed) (a : list Z) (fuel : nat) : prop_res :=
  match fuel with
  | O => PFail
  | S n =>
      match scan a fi None with
      | SConflict i => PConflict [i]
      | SUnit i l =>
          match prop fi (l :: a) n with
          | PConflict hs => PConflict (i :: hs)
          | r => r
          end
      | SBranch l => PBranch l
      | SAll => PSat a
      end
  end.

Inductive res :=
  | Ref (st : list step) (d' : db) (nid' : positive) (id : positive)
  | Mod (a : list Z)
  | Fail.

(** Réfutation du noeud de décisions [D] : retourne les pas qui ajoutent la clause [non D] (d'identifiant
    [id]) à la base [d], ou un modèle partiel. [nid] = premier identifiant libre. *)
Fixpoint refute (fi : indexed) (d : db) (nid : positive) (D : list Z) (fuel : nat) : res :=
  match fuel with
  | O => Fail
  | S n =>
      match prop fi D fuel with
      | PConflict hs =>
          let c := map Z.opp D in
          Ref [Add nid c hs] (M.add nid c d) (Pos.succ nid) nid
      | PBranch l =>
          match refute fi d nid (l :: D) n with
          | Ref st1 d1 n1 id1 =>
              match refute fi d1 n1 (Z.opp l :: D) n with
              | Ref st2 d2 n2 id2 =>
                  let c := map Z.opp D in
                  Ref (st1 ++ st2 ++ [Add n2 c [id1; id2]]) (M.add n2 c d2) (Pos.succ n2) n2
              | r => r
              end
          | r => r
          end
      | PSat a => Mod a
      | PFail => Fail
      end
  end.

Inductive result :=
  | Unsat (p : list step)
  | Sat (v : valuation)
  | Unknown.

Definition val_of (a : list Z) : valuation := fun x => existsb (Z.eqb x) a.

(** [Unknown] : littéral 0 dans la formule, ou carburant épuisé (le carburant initial majore le nombre de variables). *)
Definition solve (f : cnf) : result :=
  if forallb nonzero_clause f then
    match refute (index f 1) (load f 1%positive (M.empty clause)) (after f 1%positive) []
                 (S (length (concat f))) with
    | Ref st _ _ _ => Unsat st
    | Mod a => Sat (val_of a)
    | Fail => Unknown
    end
  else Unknown.

(** * Preuve *)

Definition mono (d d' : db) : Prop := forall i c, M.find i d = Some c -> M.find i d' = Some c.
Definition fresh (d : db) (n : positive) : Prop := forall i c, M.find i d = Some c -> (i < n)%positive.
Definition inc (fi : indexed) (d : db) : Prop := forall i c, In (i, c) fi -> M.find i d = Some c.
Definition wf_fi (fi : indexed) : Prop := forall i c l, In (i, c) fi -> In l c -> l <> 0.
Definition cons_ (a : list Z) : Prop := forall x, In x a -> ~ In (- x) a.
Definition wf_dec (D : list Z) : Prop := (forall x, In x D -> x <> 0) /\ cons_ D.
Definition okb (a : list Z) (l : Z) : Prop := l <> 0 /\ ~ In l a /\ ~ In (- l) a.

Lemma mono_trans : forall d1 d2 d3, mono d1 d2 -> mono d2 d3 -> mono d1 d3.
Proof. intros d1 d2 d3 H12 H23 i c H. apply H23, H12, H. Qed.

Lemma mono_add : forall d id c, fresh d id -> mono d (M.add id c d).
Proof.
  intros d id c Hfr i c' H. rewrite M.gso; [exact H|].
  intros ->. pose proof (Hfr _ _ H). lia.
Qed.

Lemma fresh_add : forall d n id c, fresh d n -> (id < n)%positive -> fresh (M.add id c d) n.
Proof.
  intros d n id c Hfr Hlt i c' H.
  destruct (Pos.eq_dec i id) as [->|Hne]; [exact Hlt|].
  rewrite M.gso in H by exact Hne. exact (Hfr _ _ H).
Qed.

Lemma fresh_none : forall d n, fresh d n -> M.find n d = None.
Proof.
  intros d n Hfr. destruct (M.find n d) as [c|] eqn:Hf; [|reflexivity].
  pose proof (Hfr _ _ Hf). lia.
Qed.

Lemma inc_mono : forall fi d d', inc fi d -> mono d d' -> inc fi d'.
Proof. intros fi d d' Hi Hm i c H. apply Hm, Hi, H. Qed.

(** ** Chargement *)

Lemma load_preserves : forall f i d j, (j < i)%positive -> M.find j (load f i d) = M.find j d.
Proof.
  induction f as [|a f IH]; intros i d j Hj; simpl; [reflexivity|].
  rewrite IH by lia. rewrite M.gso; [reflexivity|]. intros ->. lia.
Qed.

Lemma index_inc : forall f i d j c, In (j, c) (index f i) -> M.find j (load f i d) = Some c.
Proof.
  induction f as [|a f IH]; simpl; intros i d j c H; [contradiction|].
  destruct H as [H|H].
  - injection H as <- <-. rewrite load_preserves by lia. apply M.gss.
  - apply IH. exact H.
Qed.

Lemma load_fresh : forall f i d, fresh d i -> fresh (load f i d) (after f i).
Proof.
  induction f as [|a f IH]; simpl; intros i d Hd; [exact Hd|].
  apply IH. apply fresh_add; [|lia].
  intros j c Hj. pose proof (Hd _ _ Hj). lia.
Qed.

Lemma index_of : forall f i c, In c f -> exists j, In (j, c) (index f i).
Proof.
  induction f as [|a f IH]; simpl; intros i c H; [contradiction|].
  destruct H as [<-|H].
  - exists i. left. reflexivity.
  - destruct (IH (Pos.succ i) c H) as [j Hj]. exists j. right. exact Hj.
Qed.

Lemma nonzero_in : forall c l, nonzero_clause c = true -> In l c -> l <> 0.
Proof.
  intros c l H Hl. unfold nonzero_clause in H. rewrite forallb_forall in H.
  pose proof (H l Hl) as H0. apply negb_true_iff in H0. apply Z.eqb_neq in H0. exact H0.
Qed.

Lemma wf_fi_index : forall f i, forallb nonzero_clause f = true -> wf_fi (index f i).
Proof.
  induction f as [|a f IH]; simpl; intros i Hnz j c l Hin Hl; [contradiction|].
  apply andb_true_iff in Hnz as [Ha Hf].
  destruct Hin as [H|H].
  - injection H as <- <-. exact (nonzero_in _ _ Ha Hl).
  - exact (IH (Pos.succ i) Hf j c l H Hl).
Qed.

(** ** Littéraux, réduction *)

Lemma satisfied_true : forall a l, In l a -> satisfied a l = true.
Proof. intros a l H. unfold satisfied. apply existsb_exists. exists l. split; [exact H|apply Z.eqb_refl]. Qed.

Lemma satisfied_false : forall a l, satisfied a l = false -> ~ In l a.
Proof. intros a l H Hin. pose proof (satisfied_true a l Hin). congruence. Qed.

Lemma falsified_true : forall a l, l <> 0 -> In (- l) a -> falsified a l = true.
Proof.
  intros a l Hl H. unfold falsified. apply andb_true_iff. split.
  - apply negb_true_iff, Z.eqb_neq. exact Hl.
  - apply existsb_exists. exists (- l). split; [exact H|apply Z.eqb_refl].
Qed.

Lemma falsified_false : forall a l, l <> 0 -> falsified a l = false -> ~ In (- l) a.
Proof. intros a l Hl H Hin. pose proof (falsified_true a l Hl Hin). congruence. Qed.

Lemma reduce_ok : forall a c r,
  (forall l, In l c -> l <> 0) -> reduce a c = Some r -> forall l, In l r -> okb a l.
Proof.
  intros a c. induction c as [|m c IH]; intros r Hnz Hr l Hl; simpl in Hr.
  - injection Hr as <-. destruct Hl.
  - destruct (satisfied a m) eqn:Hs; [discriminate|].
    destruct (reduce a c) as [r'|] eqn:Hrc; [|discriminate].
    assert (Hnz' : forall l, In l c -> l <> 0) by (intros k Hk; apply Hnz; right; exact Hk).
    destruct (falsified a m) eqn:Hf.
    + injection Hr as <-. exact (IH r' Hnz' eq_refl l Hl).
    + injection Hr as <-. destruct Hl as [<-|Hl].
      * assert (Hm : m <> 0) by (apply Hnz; left; reflexivity).
        refine (conj Hm (conj _ _)).
        -- exact (satisfied_false _ _ Hs).
        -- exact (falsified_false _ _ Hm Hf).
      * exact (IH r' Hnz' eq_refl l Hl).
Qed.

Lemma reduce_none : forall a c,
  reduce a c = None -> exists l, In l c /\ In l a.
Proof.
  intros a c. induction c as [|m c IH]; intros Hr; simpl in Hr; [discriminate|].
  destruct (satisfied a m) eqn:Hs.
  - exists m. split; [left; reflexivity|].
    unfold satisfied in Hs. apply existsb_exists in Hs as [x [Hx He]].
    apply Z.eqb_eq in He. subst x. exact Hx.
  - destruct (reduce a c) as [r|] eqn:Hrc; [destruct (falsified a m); discriminate|].
    destruct (IH eq_refl) as [l [H1 H2]]. exists l. split; [right; exact H1|exact H2].
Qed.

Lemma reduce_negD : forall a D,
  (forall x, In x D -> In x a /\ x <> 0 /\ ~ In (- x) a) ->
  reduce a (map Z.opp D) = Some [].
Proof.
  intros a D. induction D as [|x D IH]; intros H; simpl; [reflexivity|].
  destruct (H x (or_introl eq_refl)) as [Hx [Hx0 Hnx]].
  assert (Hs : satisfied a (- x) = false).
  { destruct (satisfied a (- x)) eqn:E; [|reflexivity]. unfold satisfied in E.
    apply existsb_exists in E as [y [Hy He]]. apply Z.eqb_eq in He. subst y. contradiction. }
  rewrite Hs. rewrite IH by (intros y Hy; apply H; right; exact Hy).
  assert (Hf : falsified a (- x) = true).
  { apply falsified_true; [lia|]. rewrite Z.opp_involutive. exact Hx. }
  rewrite Hf. reflexivity.
Qed.

Lemma map_opp_opp : forall D, map Z.opp (map Z.opp D) = D.
Proof. induction D as [|x D IH]; simpl; [reflexivity|]. rewrite Z.opp_involutive, IH. reflexivity. Qed.

Lemma nonzero_map : forall D, (forall x, In x D -> x <> 0) -> nonzero_clause (map Z.opp D) = true.
Proof.
  intros D H. unfold nonzero_clause. rewrite forallb_forall. intros x Hx.
  apply in_map_iff in Hx as [y [<- Hy]]. apply negb_true_iff, Z.eqb_neq. specialize (H y Hy). lia.
Qed.

Lemma add_ok_intro : forall d id c hs,
  nonzero_clause c = true -> M.find id d = None -> rup d (map Z.opp c) hs = true ->
  add_ok d id c hs = true.
Proof.
  intros d id c hs H1 H2 H3. unfold add_ok. rewrite H1, H2. simpl. exact H3.
Qed.

(** ** Affectations *)

Lemma okb_cons : forall a l, cons_ a -> okb a l -> cons_ (l :: a).
Proof.
  intros a l Hc [Hl0 [Hl Hnl]] x [<-|Hx] [E|Hy].
  - lia.
  - exact (Hnl Hy).
  - apply Hnl. assert (x = - l) by lia. subst x. exact Hx.
  - exact (Hc x Hx Hy).
Qed.

Lemma okb_neg : forall a l, okb a l -> okb a (- l).
Proof.
  intros a l [H0 [H1 H2]]. refine (conj _ (conj _ _)); [lia| |].
  - exact H2.
  - rewrite Z.opp_involutive. exact H1.
Qed.

Lemma wf_dec_cons : forall D l, wf_dec D -> okb D l -> wf_dec (l :: D).
Proof.
  intros D l [Hnz Hc] Hok. split.
  - intros x [<-|Hx]; [exact (proj1 Hok)|apply Hnz, Hx].
  - exact (okb_cons D l Hc Hok).
Qed.

(** ** Les fonctions de recherche *)

Lemma satisfied_in : forall a x, satisfied a x = true -> In x a.
Proof.
  intros a x H. unfold satisfied in H. apply existsb_exists in H as [y [Hy He]].
  apply Z.eqb_eq in He. subst y. exact Hy.
Qed.

Lemma falsified_in : forall a x, falsified a x = true -> In (- x) a.
Proof.
  intros a x H. unfold falsified in H. apply andb_prop in H as [_ H].
  apply existsb_exists in H as [y [Hy He]]. apply Z.eqb_eq in He. subst y. exact Hy.
Qed.

Lemma fresh_weak : forall d n m, fresh d n -> (n <= m)%positive -> fresh d m.
Proof. intros d n m Hf Hl i c H. pose proof (Hf _ _ H). lia. Qed.

Lemma okb_weak : forall a u l, okb (u :: a) l -> okb a l.
Proof. intros a u l [H0 [H1 H2]]. refine (conj H0 (conj _ _)); intro H; [apply H1|apply H2]; right; exact H. Qed.

Lemma Hnz_of : forall (c : clause), (forall l, In l c -> l <> 0) -> nonzero_clause c = true.
Proof.
  intros c H. unfold nonzero_clause. rewrite forallb_forall. intros x Hx.
  apply negb_true_iff, Z.eqb_neq. exact (H x Hx).
Qed.

(** ** Équations des fonctions de recherche *)

Lemma prop_O : forall fi a, prop fi a O = PFail.
Proof. reflexivity. Qed.

Lemma prop_S : forall fi a n, prop fi a (S n) =
  match scan a fi None with
  | SConflict i => PConflict [i]
  | SUnit i l =>
      match prop fi (l :: a) n with
      | PConflict hs => PConflict (i :: hs)
      | r => r
      end
  | SBranch l => PBranch l
  | SAll => PSat a
  end.
Proof. reflexivity. Qed.

Lemma refute_O : forall fi d nid D, refute fi d nid D O = Fail.
Proof. reflexivity. Qed.

Lemma refute_S : forall fi d nid D n, refute fi d nid D (S n) =
  match prop fi D (S n) with
  | PConflict hs =>
      let c := map Z.opp D in
      Ref [Add nid c hs] (M.add nid c d) (Pos.succ nid) nid
  | PBranch l =>
      match refute fi d nid (l :: D) n with
      | Ref st1 d1 n1 id1 =>
          match refute fi d1 n1 (Z.opp l :: D) n with
          | Ref st2 d2 n2 id2 =>
              let c := map Z.opp D in
              Ref (st1 ++ st2 ++ [Add n2 c [id1; id2]]) (M.add n2 c d2) (Pos.succ n2) n2
          | r => r
          end
      | r => r
      end
  | PSat a => Mod a
  | PFail => Fail
  end.
Proof. reflexivity. Qed.

Arguments prop : simpl never.
Arguments refute : simpl never.

(** ** Spécification de [scan] *)

Lemma scan_spec : forall fi a bc,
  wf_fi fi -> (forall l0, bc = Some l0 -> okb a l0) ->
  match scan a fi bc with
  | SConflict i => exists c, In (i, c) fi /\ reduce a c = Some []
  | SUnit i l => exists c, In (i, c) fi /\ reduce a c = Some [l] /\ okb a l
  | SBranch l => okb a l
  | SAll => bc = None /\ forall i c, In (i, c) fi -> reduce a c = None
  end.
Proof.
  induction fi as [|[i c] rest IH]; intros a bc Hwf Hbc; simpl.
  - destruct bc as [l|].
    + exact (Hbc l eq_refl).
    + split; [reflexivity|]. intros i c [].
  - assert (Hwf' : wf_fi rest) by (intros j c' l H; exact (Hwf j c' l (or_intror H))).
    assert (Hnz : forall l, In l c -> l <> 0) by (intros l Hl; exact (Hwf i c l (or_introl eq_refl) Hl)).
    destruct (reduce a c) as [r|] eqn:Hr.
    + destruct r as [|l r'].
      * exists c. split; [left; reflexivity|exact Hr].
      * destruct r' as [|l2 r2].
        -- exists c. split; [left; reflexivity|]. split; [exact Hr|].
           exact (reduce_ok a c [l] Hnz Hr l (or_introl eq_refl)).
        -- assert (Hl : okb a l) by exact (reduce_ok a c (l :: l2 :: r2) Hnz Hr l (or_introl eq_refl)).
           assert (Hb : forall l0, upd bc l = Some l0 -> okb a l0).
           { intros l0 H0. destruct bc as [x|]; simpl in H0.
             - exact (Hbc l0 H0).
             - injection H0 as <-. exact Hl. }
           pose proof (IH a (upd bc l) Hwf' Hb) as H.
           destruct (scan a rest (upd bc l)) as [j|j k|k|]; try exact H.
           ++ destruct H as [c' [Hin Hr']]. exists c'. split; [right; exact Hin|exact Hr'].
           ++ destruct H as [c' [Hin [Hr' Hk]]]. exists c'. split; [right; exact Hin|]. split; assumption.
           ++ destruct H as [Hu Hall]. destruct bc as [x|]; simpl in Hu; [discriminate|discriminate].
    + pose proof (IH a bc Hwf' Hbc) as H.
      destruct (scan a rest bc) as [j|j k|k|]; try exact H.
      * destruct H as [c' [Hin Hr']]. exists c'. split; [right; exact Hin|exact Hr'].
      * destruct H as [c' [Hin [Hr' Hk]]]. exists c'. split; [right; exact Hin|]. split; assumption.
      * destruct H as [Hu Hall]. split; [exact Hu|].
        intros j c' [Hin|Hin].
        -- injection Hin as <- <-. exact Hr.
        -- exact (Hall j c' Hin).
Qed.

(** ** Spécification de [prop] *)

Definition prop_post (fi : indexed) (d : db) (a : list Z) (r : prop_res) : Prop :=
  match r with
  | PConflict hs => rup d a hs = true
  | PBranch l => okb a l
  | PSat a' => cons_ a' /\ forall i c, In (i, c) fi -> reduce a' c = None
  | PFail => True
  end.

Lemma prop_spec : forall fuel fi d a,
  wf_fi fi -> inc fi d -> cons_ a -> prop_post fi d a (prop fi a fuel).
Proof.
  induction fuel as [|n IH]; intros fi d a Hwf Hinc Hc.
  - rewrite prop_O. exact I.
  - rewrite prop_S.
    generalize (scan_spec fi a None Hwf (fun l0 H => ltac:(discriminate))).
    destruct (scan a fi None) as [i|i l|l|] eqn:Hs; intro Hsp.
    + destruct Hsp as [c [Hin Hr]]. simpl.
      rewrite (Hinc i c Hin), Hr. reflexivity.
    + destruct Hsp as [c [Hin [Hr Hok]]].
      pose proof (IH fi d (l :: a) Hwf Hinc (okb_cons a l Hc Hok)) as Hp.
      revert Hp. destruct (prop fi (l :: a) n) as [hs|l'|a'|]; intro Hp.
      * simpl. rewrite (Hinc i c Hin), Hr. exact Hp.
      * exact (okb_weak a l l' Hp).
      * exact Hp.
      * exact I.
    + exact Hsp.
    + destruct Hsp as [_ Hall]. split; [exact Hc|exact Hall].
Qed.

(** ** Spécification de [refute] *)

Definition post (fi : indexed) (d : db) (D : list Z) (r : res) : Prop :=
  match r with
  | Ref st d' n' id =>
      exists pre hs dpre, st = pre ++ [Add id (map Z.opp D) hs] /\ exec d pre = Some dpre
        /\ add_ok dpre id (map Z.opp D) hs = true /\ d' = M.add id (map Z.opp D) dpre
        /\ fresh d' n' /\ mono d d'
  | Mod a => cons_ a /\ forall i c, In (i, c) fi -> reduce a c = None
  | Fail => True
  end.

Lemma post_exec : forall fi d D st d' n' id,
  post fi d D (Ref st d' n' id) -> exec d st = Some d'.
Proof.
  intros fi d D st d' n' id [pre [hs [dpre [-> [He [Hok [-> _]]]]]]].
  rewrite exec_app, He. simpl. rewrite Hok. reflexivity.
Qed.

Lemma post_find : forall fi d D st d' n' id,
  post fi d D (Ref st d' n' id) -> M.find id d' = Some (map Z.opp D).
Proof.
  intros fi d D st d' n' id [pre [hs [dpre [_ [_ [_ [-> _]]]]]]]. apply M.gss.
Qed.

Lemma rup_branch : forall (d : db) D l id1 id2, wf_dec D -> okb D l ->
  M.find id1 d = Some (map Z.opp (l :: D)) ->
  M.find id2 d = Some (map Z.opp (Z.opp l :: D)) ->
  rup d D [id1; id2] = true.
Proof.
  intros d D l id1 id2 [Hnz Hc] [Hl0 [Hl Hnl]] H1 H2.
  assert (Hneg : forall a, (forall x, In x D -> In x a) -> (forall x, In x D -> ~ In (- x) a) ->
                 reduce a (map Z.opp D) = Some []).
  { intros a Ha Hna. apply reduce_negD. intros x Hx. refine (conj (Ha x Hx) (conj (Hnz x Hx) (Hna x Hx))). }
  simpl in H1, H2. rewrite Z.opp_involutive in H2.
  cbn [rup]. rewrite H1. cbn [map reduce].
  assert (Hs : satisfied D (- l) = false).
  { destruct (satisfied D (- l)) eqn:E; [|reflexivity]. exfalso. exact (Hnl (satisfied_in _ _ E)). }
  rewrite Hs. rewrite (Hneg D (fun x Hx => Hx) Hc).
  assert (Hf : falsified D (- l) = false).
  { destruct (falsified D (- l)) eqn:E; [|reflexivity]. exfalso. apply falsified_in in E.
    rewrite Z.opp_involutive in E. exact (Hl E). }
  rewrite Hf. cbn [map reduce]. rewrite H2. cbn [map reduce].
  assert (Hs2 : satisfied (- l :: D) l = false).
  { destruct (satisfied (- l :: D) l) eqn:E; [|reflexivity]. exfalso. apply satisfied_in in E.
    destruct E as [E|E]; [lia|exact (Hl E)]. }
  rewrite Hs2.
  assert (Hr : reduce (- l :: D) (map Z.opp D) = Some []).
  { apply Hneg; [intros x Hx; right; exact Hx|].
    intros x Hx [E|E].
    - assert (x = l) by lia. subst x. exact (Hl Hx).
    - exact (Hc x Hx E). }
  rewrite Hr.
  assert (Hf2 : falsified (- l :: D) l = true).
  { apply falsified_true; [exact Hl0|left; reflexivity]. }
  rewrite Hf2. reflexivity.
Qed.

Lemma refute_spec : forall fuel fi d nid D,
  wf_fi fi -> fresh d nid -> inc fi d -> wf_dec D -> post fi d D (refute fi d nid D fuel).
Proof.
  induction fuel as [|n IH]; intros fi d nid D Hwf Hfr Hinc HD.
  - rewrite refute_O. exact I.
  - rewrite refute_S.
    pose proof (prop_spec (S n) fi d D Hwf Hinc (proj2 HD)) as Hp.
    revert Hp. destruct (prop fi D (S n)) as [hs|l|a|]; intro Hp.
    + simpl. exists [], hs, d. split; [reflexivity|]. split; [reflexivity|].
      assert (Hok : add_ok d nid (map Z.opp D) hs = true).
      { apply add_ok_intro.
        - exact (nonzero_map D (proj1 HD)).
        - exact (fresh_none d nid Hfr).
        - rewrite map_opp_opp. exact Hp. }
      split; [exact Hok|]. split; [reflexivity|]. split.
      * apply fresh_add; [apply (fresh_weak d nid); [exact Hfr|lia]|lia].
      * apply mono_add. exact Hfr.
    + pose proof (IH fi d nid (l :: D) Hwf Hfr Hinc (wf_dec_cons D l HD Hp)) as H1.
      revert H1. destruct (refute fi d nid (l :: D) n) as [st1 d1 n1 id1|a|] eqn:E1; intro H1.
      * pose proof (post_exec _ _ _ _ _ _ _ H1) as Hx1.
        pose proof (post_find _ _ _ _ _ _ _ H1) as Hf1.
        destruct H1 as [pre1 [hs1 [dpre1 [Hst1 [He1 [Hok1 [Hd1 [Hfr1 Hm1]]]]]]]].
        pose proof (IH fi d1 n1 (- l :: D) Hwf Hfr1 (inc_mono fi d d1 Hinc Hm1)
                      (wf_dec_cons D (- l) HD (okb_neg D l Hp))) as H2.
        revert H2. destruct (refute fi d1 n1 (- l :: D) n) as [st2 d2 n2 id2|a|] eqn:E2; intro H2.
        -- pose proof (post_exec _ _ _ _ _ _ _ H2) as Hx2.
           pose proof (post_find _ _ _ _ _ _ _ H2) as Hf2.
           destruct H2 as [pre2 [hs2 [dpre2 [Hst2 [He2 [Hok2 [Hd2 [Hfr2 Hm2]]]]]]]].
           assert (Hf1' : M.find id1 d2 = Some (map Z.opp (l :: D))) by exact (Hm2 _ _ Hf1).
           simpl. exists (st1 ++ st2), [id1; id2], d2.
           split; [rewrite <- app_assoc; reflexivity|].
           split; [rewrite exec_app, Hx1; exact Hx2|].
           assert (Hok : add_ok d2 n2 (map Z.opp D) [id1; id2] = true).
           { apply add_ok_intro.
             - exact (nonzero_map D (proj1 HD)).
             - exact (fresh_none d2 n2 Hfr2).
             - rewrite map_opp_opp. exact (rup_branch d2 D l id1 id2 HD Hp Hf1' Hf2). }
           split; [exact Hok|]. split; [reflexivity|]. split.
           ++ apply fresh_add; [apply (fresh_weak d2 n2); [exact Hfr2|lia]|lia].
           ++ exact (mono_trans _ _ _ (mono_trans _ _ _ Hm1 Hm2) (mono_add d2 n2 _ Hfr2)).
        -- exact H2.
        -- exact I.
      * exact H1.
      * exact I.
    + exact Hp.
    + exact I.
Qed.

(** ** Théorèmes principaux *)

Lemma model_lit : forall a l, cons_ a -> In l a -> eval_lit (val_of a) l = true.
Proof.
  intros a l Hc Hl. unfold eval_lit, val_of.
  destruct (l >? 0) eqn:Hg.
  - apply existsb_exists. exists l. split; [exact Hl|apply Z.eqb_refl].
  - assert (E : existsb (Z.eqb (- l)) a = false).
    { destruct (existsb (Z.eqb (- l)) a) eqn:E; [|reflexivity].
      exfalso. apply existsb_exists in E as [y [Hy He]]. apply Z.eqb_eq in He. subst y.
      exact (Hc l Hl Hy). }
    rewrite E. reflexivity.
Qed.

Section Setup.
  Variable f : cnf.
  Hypothesis Hnz : forallb nonzero_clause f = true.

  Lemma setup_post : forall fuel,
    post (index f 1) (load f 1%positive (M.empty clause)) [] (refute (index f 1) (load f 1%positive (M.empty clause)) (after f 1%positive) [] fuel).
  Proof.
    intro fuel. apply refute_spec.
    - exact (wf_fi_index f 1%positive Hnz).
    - apply load_fresh. intros i c H. rewrite M.gempty in H. discriminate.
    - intros i c H. exact (index_inc f 1%positive _ i c H).
    - split; [intros x []|intros x []].
  Qed.
End Setup.

Theorem solve_unsat_sound : forall f p, solve f = Unsat p -> lrat_check f p = true.
Proof.
  intros f p H. unfold solve in H.
  destruct (forallb nonzero_clause f) eqn:Hnz; [|discriminate].
  pose proof (setup_post f Hnz (S (length (concat f)))) as Hp.
  revert H Hp.
  destruct (refute (index f 1) (load f 1%positive (M.empty clause)) (after f 1%positive) []
              (S (length (concat f)))) as [st d' n' id|a|]; intros H Hp; try discriminate.
  injection H as <-.
  destruct Hp as [pre [hs [dpre [-> [He [Hok _]]]]]].
  unfold lrat_check. apply (run_exec pre _ dpre).
  - exact He.
  - simpl. simpl in Hok. rewrite Hok. reflexivity.
Qed.

Theorem solve_sat_sound : forall f v, solve f = Sat v -> sat_cnf v f.
Proof.
  intros f v H. unfold solve in H.
  destruct (forallb nonzero_clause f) eqn:Hnz; [|discriminate].
  pose proof (setup_post f Hnz (S (length (concat f)))) as Hp.
  revert H Hp.
  destruct (refute (index f 1) (load f 1%positive (M.empty clause)) (after f 1%positive) []
              (S (length (concat f)))) as [st d' n' id|a|]; intros H Hp; try discriminate.
  injection H as <-.
  destruct Hp as [Hc Hall].
  intros c Hc'. destruct (index_of f 1%positive c Hc') as [j Hj].
  pose proof (Hall j c Hj) as Hr.
  destruct (reduce_none a c Hr) as [l [Hlc Hla]].
  exists l. split; [exact Hlc|exact (model_lit a l Hc Hla)].
Qed.

Print Assumptions solve_unsat_sound.
Print Assumptions solve_sat_sound.

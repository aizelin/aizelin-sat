(** Solveur CDCL (propagation unitaire, décision, analyse 1-UIP, apprentissage, retour arrière non chronologique)
    qui produit un certificat LRAT. Le carburant est explicite : [Unknown] si épuisé.
    Correction indépendante de la qualité de l'analyse : une clause apprise n'entre dans la base (et dans la
    preuve) que si le vérificateur [add_ok] l'accepte ; un modèle n'est rendu que s'il satisfait la formule.
    - [solve_cdcl_unsat_sound] : [Unsat p] implique [lrat_check f p = true] ;
    - [solve_cdcl_sat_sound]   : [Sat v] implique [sat_cnf v f].
    Hors périmètre : complétude (progrès, terminaison avec un carburant donné), suppression de clauses. *)
From Stdlib Require Import ZArith List PArith FMapPositive Bool Lia.
From AizelinSAT Require Import Lrat Dpll Analyze Trace.
Import ListNotations.
Open Scope Z_scope.

Inductive cres :=
  | CUnsat (p : list step)
  | CSat (a : list Z)
  | CFuel
  | CFail.

(** Boucle principale. [cl] : clauses (formule et apprises) ; [d] : base du vérificateur ; [nid] : premier
    identifiant libre ; [acc] : pas de preuve déjà émis ; [tr] : trace ; [lv] : niveau de décision courant.
    Sur un conflit, le niveau [L] est le plus grand niveau de la clause conflit ; on revient d'abord au niveau [L].
    [CFuel] : carburant épuisé ; [CFail] : refus du vérificateur (prouvé impossible par [cdcl_no_fail]). *)
Fixpoint cdcl (fuel : nat) (cl : indexed) (d : db) (nid : positive) (acc : list step)
  (tr : trail) (lv : nat) : cres :=
  match fuel with
  | O => CFuel
  | S n =>
      match scan (assign tr) cl None with
      | SAll => CSat (assign tr)
      | SUnit i l => cdcl n cl d nid acc ((l, lv, Some i) :: tr) lv
      | SBranch l => cdcl n cl d nid acc ((l, S lv, None) :: tr) (S lv)
      | SConflict i =>
          match M.find i d with
          | None => CFail
          | Some cc =>
              if Nat.eqb (clause_lvl tr cc) 0%nat then
                if add_ok d nid [] (level0_hints (backjump tr (clause_lvl tr cc)) ++ [i])
                then CUnsat (acc ++ [Add nid [] (level0_hints (backjump tr (clause_lvl tr cc)) ++ [i])])
                else CFail
              else
                match learn d (backjump tr (clause_lvl tr cc)) (clause_lvl tr cc) i with
                | None => CFail
                | Some (c, hs) =>
                    if add_ok d nid c hs then
                      cdcl n ((nid, c) :: cl) (M.add nid c d) (Pos.succ nid) (acc ++ [Add nid c hs])
                           (backjump (backjump tr (clause_lvl tr cc))
                              (bj_level (backjump tr (clause_lvl tr cc)) (clause_lvl tr cc) c))
                           (bj_level (backjump tr (clause_lvl tr cc)) (clause_lvl tr cc) c)
                    else CFail
                end
          end
      end
  end.

Definition check_model (f : cnf) (a : list Z) : bool := forallb (existsb (eval_lit (val_of a))) f.

Definition solve_cdcl (f : cnf) (fuel : nat) : result :=
  match cdcl fuel (index f 1) (load f 1%positive (M.empty clause)) (after f 1%positive) [] [] 0%nat with
  | CUnsat p => Unsat p
  | CSat a => if check_model f a then Sat (val_of a) else Unknown
  | CFuel => Unknown
  | CFail => Unknown
  end.

(** * Correction *)

Lemma cdcl_unsat_sound : forall fuel cl d nid acc tr lv d0 p,
  exec d0 acc = Some d -> cdcl fuel cl d nid acc tr lv = CUnsat p -> run d0 p = true.
Proof.
  induction fuel as [|n IH]; intros cl d nid acc tr lv d0 p He H; simpl in H; [discriminate|].
  destruct (scan (assign tr) cl None) as [i|i l|l|]; try discriminate.
  - destruct (M.find i d) as [cc|]; [|discriminate].
    destruct (Nat.eqb (clause_lvl tr cc) 0%nat).
    + destruct (add_ok d nid [] (level0_hints (backjump tr (clause_lvl tr cc)) ++ [i])) eqn:Hok; [|discriminate].
      injection H as <-.
      apply (run_exec acc d0 d); [exact He|]. simpl. rewrite Hok. reflexivity.
    + destruct (learn d (backjump tr (clause_lvl tr cc)) (clause_lvl tr cc) i) as [[c hs]|]; [|discriminate].
      destruct (add_ok d nid c hs) eqn:Hok; [|discriminate].
      refine (IH _ _ _ _ _ _ d0 p _ H).
      rewrite exec_app, He. simpl. rewrite Hok. reflexivity.
  - exact (IH _ _ _ _ _ _ d0 p He H).
  - exact (IH _ _ _ _ _ _ d0 p He H).
Qed.

Theorem solve_cdcl_unsat_sound : forall f fuel p, solve_cdcl f fuel = Unsat p -> lrat_check f p = true.
Proof.
  intros f fuel p H. unfold solve_cdcl in H.
  destruct (cdcl fuel (index f 1) (load f 1%positive (M.empty clause)) (after f 1%positive) [] [] 0%nat)
    as [q|a| |] eqn:E; try discriminate.
  - injection H as <-.
    exact (cdcl_unsat_sound fuel _ _ _ [] _ _ _ q eq_refl E).
  - destruct (check_model f a); discriminate.
Qed.

Lemma check_model_sound : forall f a, check_model f a = true -> sat_cnf (val_of a) f.
Proof.
  intros f a H c Hc. unfold check_model in H. rewrite forallb_forall in H.
  apply sat_clause_iff. exact (H c Hc).
Qed.

Theorem solve_cdcl_sat_sound : forall f fuel v, solve_cdcl f fuel = Sat v -> sat_cnf v f.
Proof.
  intros f fuel v H. unfold solve_cdcl in H.
  destruct (cdcl fuel (index f 1) (load f 1%positive (M.empty clause)) (after f 1%positive) [] [] 0%nat)
    as [q|a| |]; try discriminate.
  destruct (check_model f a) eqn:Hm; [|discriminate].
  injection H as <-. exact (check_model_sound f a Hm).
Qed.

(** * La boucle ne rencontre jamais de refus du vérificateur *)

Theorem cdcl_no_fail : forall fuel K d nid acc tr lv, Inv K d nid tr lv -> cdcl fuel K d nid acc tr lv <> CFail.
Proof.
  induction fuel as [|n IH]; intros K d nid acc tr lv HI; [discriminate|].
  pose proof HI as HI0. destruct HI0 as [Hwf [Hinc [Hfr [Hok [Hlo Hle]]]]].
  assert (Hwfi : wf_fi K) by (intros i c l Hin Hl; exact (proj1 (Hwf i c Hin) l Hl)).
  pose proof (scan_spec K (assign tr) None Hwfi (fun l0 H => ltac:(discriminate))) as Hs.
  cbn [cdcl]. destruct (scan (assign tr) K None) as [i|i l|l|] eqn:Es.
  - destruct Hs as [cc [Hin Hred]].
    rewrite (Hinc i cc Hin).
    destruct (Hwf i cc Hin) as [Hnz0 Hnd0].
    destruct (conflict_prep K tr cc Hok Hlo Hred Hnz0 _ eq_refl) as [Hred1 Hcnt].
    pose proof (backjump_trail_ok K tr (clause_lvl tr cc) Hok) as Hok1.
    pose proof (backjump_lvl_ok tr (clause_lvl tr cc) Hlo) as Hlo1.
    pose proof (backjump_le tr (clause_lvl tr cc) Hlo) as Hle1.
    destruct (Nat.eqb (clause_lvl tr cc) 0%nat) eqn:EL.
    + apply Nat.eqb_eq in EL.
      assert (Hadd : add_ok d nid [] (level0_hints (backjump tr (clause_lvl tr cc)) ++ [i]) = true).
      { apply add_ok_intro; [reflexivity|exact (fresh_none d nid Hfr)|]. simpl.
        refine (rup_chain_end _ d [] (assign (backjump tr (clause_lvl tr cc))) i cc _ (Hinc i cc Hin) Hred1).
        apply (chain_level0 K d _ Hinc Hok1).
        intros e He Hr. pose proof (Hle1 e He) as H1. rewrite EL in H1.
        pose proof (lvl_ok_rsn _ e Hlo1 He Hr). lia. }
      rewrite Hadd. discriminate.
    + apply Nat.eqb_neq in EL.
      destruct (learn_never_refused K d nid _ (clause_lvl tr cc) i cc Hwf Hinc Hfr Hok1 Hlo1 Hle1 Hin Hred1
                  (Hcnt (proj1 (Nat.neq_0_lt_0 _) EL))) as [c [hs [Hl [Hadd [Hnzc Hndc]]]]].
      rewrite Hl, Hadd.
      exact (IH _ _ _ _ _ _ (inv_learn K d nid _ c _ Hwf Hinc Hfr Hok1 Hlo1 Hnzc Hndc)).
  - destruct Hs as [cc [Hin [Hred Hokb]]].
    exact (IH _ _ _ _ _ _ (inv_unit K d nid tr lv i l cc HI Hin Hred Hokb)).
  - exact (IH _ _ _ _ _ _ (inv_branch K d nid tr lv l HI Hs)).
  - discriminate.
Qed.

Print Assumptions cdcl_no_fail.
Print Assumptions solve_cdcl_unsat_sound.
Print Assumptions solve_cdcl_sat_sound.

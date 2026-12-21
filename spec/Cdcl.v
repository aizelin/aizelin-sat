(** Solveur CDCL (propagation unitaire, décision, analyse 1-UIP, apprentissage, retour arrière non chronologique)
    qui produit un certificat LRAT. Le carburant est explicite : [Unknown] si épuisé.
    Correction indépendante de la qualité de l'analyse : une clause apprise n'entre dans la base (et dans la
    preuve) que si le vérificateur [add_ok] l'accepte ; un modèle n'est rendu que s'il satisfait la formule.
    - [solve_cdcl_unsat_sound] : [Unsat p] implique [lrat_check f p = true] ;
    - [solve_cdcl_sat_sound]   : [Sat v] implique [sat_cnf v f].
    Hors périmètre : complétude (progrès, terminaison avec un carburant donné), suppression de clauses. *)
From Stdlib Require Import ZArith List PArith FMapPositive Bool Lia.
From AizelinSAT Require Import Lrat Dpll Analyze.
Import ListNotations.
Open Scope Z_scope.

Inductive cres :=
  | CUnsat (p : list step)
  | CSat (a : list Z)
  | CFail.

(** Boucle principale. [cl] : clauses (formule et apprises) ; [d] : base du vérificateur ; [nid] : premier
    identifiant libre ; [acc] : pas de preuve déjà émis ; [tr] : trace ; [lv] : niveau de décision courant. *)
Fixpoint cdcl (fuel : nat) (cl : indexed) (d : db) (nid : positive) (acc : list step)
  (tr : trail) (lv : nat) : cres :=
  match fuel with
  | O => CFail
  | S n =>
      match scan (assign tr) cl None with
      | SAll => CSat (assign tr)
      | SUnit i l => cdcl n cl d nid acc ((l, lv, Some i) :: tr) lv
      | SBranch l => cdcl n cl d nid acc ((l, S lv, None) :: tr) (S lv)
      | SConflict i =>
          if Nat.eqb lv 0%nat then
            let hs := level0_hints tr ++ [i] in
            if add_ok d nid [] hs then CUnsat (acc ++ [Add nid [] hs]) else CFail
          else
            match learn d tr lv i with
            | None => CFail
            | Some (c, hs) =>
                if add_ok d nid c hs then
                  let bj := bj_level tr lv c in
                  cdcl n ((nid, c) :: cl) (M.add nid c d) (Pos.succ nid) (acc ++ [Add nid c hs])
                       (backjump tr bj) bj
                else CFail
            end
      end
  end.

Definition check_model (f : cnf) (a : list Z) : bool := forallb (existsb (eval_lit (val_of a))) f.

Definition solve_cdcl (f : cnf) (fuel : nat) : result :=
  match cdcl fuel (index f 1) (load f 1%positive (M.empty clause)) (after f 1%positive) [] [] 0%nat with
  | CUnsat p => Unsat p
  | CSat a => if check_model f a then Sat (val_of a) else Unknown
  | CFail => Unknown
  end.

(** * Correction *)

Lemma cdcl_unsat_sound : forall fuel cl d nid acc tr lv d0 p,
  exec d0 acc = Some d -> cdcl fuel cl d nid acc tr lv = CUnsat p -> run d0 p = true.
Proof.
  induction fuel as [|n IH]; intros cl d nid acc tr lv d0 p He H; simpl in H; [discriminate|].
  destruct (scan (assign tr) cl None) as [i|i l|l|]; try discriminate.
  - destruct (Nat.eqb lv 0%nat).
    + destruct (add_ok d nid [] (level0_hints tr ++ [i])) eqn:Hok; [|discriminate].
      injection H as <-.
      apply (run_exec acc d0 d); [exact He|]. simpl. rewrite Hok. reflexivity.
    + destruct (learn d tr lv i) as [[c hs]|]; [|discriminate].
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
    as [q|a|] eqn:E; try discriminate.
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
    as [q|a|]; try discriminate.
  destruct (check_model f a) eqn:Hm; [|discriminate].
  injection H as <-. exact (check_model_sound f a Hm).
Qed.

Print Assumptions solve_cdcl_unsat_sound.
Print Assumptions solve_cdcl_sat_sound.

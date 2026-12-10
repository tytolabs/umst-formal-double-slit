(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)

(* ================================================================== *)
(*  UMST-Formal-Double-Slit: EpistemicSensing.v                        *)
(*                                                                     *)
(*  Self-contained constructive Coq twin of Lean/EpistemicSensing.lean *)
(*  (4 def_prop predicates + 26 theorems = 30 declarations).           *)
(* ================================================================== *)

From Stdlib Require Import Reals Lra RIneq Rpower List.

Open Scope R_scope.

Record PathState := mkPathState {
  ps_dist  : R;
  ps_diag  : R;
  ps_vis   : R;
  ps_info  : R;
  ps_dist_nn  : 0 <= ps_dist;
  ps_dist_le1 : ps_dist <= 1;
  ps_diag_nn  : 0 <= ps_diag;
  ps_diag_le  : ps_diag <= ln 2;
  ps_vis_nn   : 0 <= ps_vis;
}.

Definition whichPathApplyState (rho : PathState) : PathState :=
  mkPathState
    (ps_dist rho) (ps_diag rho) 0 (ps_info rho + ps_dist rho)
    (ps_dist_nn rho) (ps_dist_le1 rho)
    (ps_diag_nn rho) (ps_diag_le rho)
    (Rle_refl 0).

Record QuantumProbe := mkQuantumProbe {
  qp_apply    : PathState -> PathState;
  qp_strength : PathState -> R;
  qp_bounds   : forall rho, 0 <= qp_strength rho /\ qp_strength rho <= 1;
}.

Definition ProbeStrength (P : QuantumProbe) (rho : PathState) : R :=
  qp_strength P rho.

Theorem ProbeStrength_nonneg (P : QuantumProbe) (rho : PathState) :
  0 <= ProbeStrength P rho.
Proof. exact (proj1 (qp_bounds P rho)). Qed.

Theorem ProbeStrength_le_one (P : QuantumProbe) (rho : PathState) :
  ProbeStrength P rho <= 1.
Proof. exact (proj2 (qp_bounds P rho)). Qed.

Definition whichPathProbe : QuantumProbe :=
  mkQuantumProbe
    whichPathApplyState
    ps_dist
    (fun rho => conj (ps_dist_nn rho) (ps_dist_le1 rho)).

Theorem whichPathProbe_apply (rho : PathState) :
  qp_apply whichPathProbe rho = whichPathApplyState rho.
Proof. reflexivity. Qed.

Theorem whichPathProbe_strength (rho : PathState) :
  ProbeStrength whichPathProbe rho = ps_dist rho.
Proof. reflexivity. Qed.

Definition IsMaxMIProbeAt (probes : QuantumProbe -> Prop) (rho : PathState) (P : QuantumProbe) : Prop :=
  probes P /\ forall Q, probes Q -> ProbeStrength Q rho <= ProbeStrength P rho.

Theorem whichPathProbe_isMax_on_singleton (rho : PathState) :
  IsMaxMIProbeAt (fun Q => Q = whichPathProbe) rho whichPathProbe.
Proof.
  split; [reflexivity |].
  intros Q ->. lra.
Qed.

Theorem whichPathProbe_strength_invariant (rho : PathState) :
  ProbeStrength whichPathProbe (qp_apply whichPathProbe rho) = ProbeStrength whichPathProbe rho.
Proof. reflexivity. Qed.

Definition whichPathMI (rho : PathState) : R := ps_diag rho.

Theorem whichPathMI_nonneg (rho : PathState) :
  0 <= whichPathMI rho.
Proof. exact (ps_diag_nn rho). Qed.

Theorem whichPathMI_le_log_two (rho : PathState) :
  whichPathMI rho <= ln 2.
Proof. exact (ps_diag_le rho). Qed.

Theorem whichPathMI_whichPath_apply (rho : PathState) :
  whichPathMI (qp_apply whichPathProbe rho) = whichPathMI rho.
Proof. reflexivity. Qed.

Definition nullProbe : QuantumProbe :=
  mkQuantumProbe
    (fun rho => rho)
    (fun _ => 0)
    (fun _ => conj (Rle_refl 0) Rle_0_1).

Theorem nullProbe_strength (rho : PathState) :
  ProbeStrength nullProbe rho = 0.
Proof. reflexivity. Qed.

Theorem nullProbe_apply (rho : PathState) :
  qp_apply nullProbe rho = rho.
Proof. reflexivity. Qed.

Definition ProbeDominatesAt (P Q : QuantumProbe) (rho : PathState) : Prop :=
  ProbeStrength Q rho <= ProbeStrength P rho.

Definition ProbeDominates (P Q : QuantumProbe) : Prop :=
  forall rho, ProbeDominatesAt P Q rho.

Theorem whichPathProbe_dominates_nullProbe :
  ProbeDominates whichPathProbe nullProbe.
Proof.
  intro rho. unfold ProbeDominatesAt, ProbeStrength. simpl.
  exact (ps_dist_nn rho).
Qed.

Theorem interference_preserved_nullProbe (rho : PathState) :
  ps_vis (qp_apply nullProbe rho) = ps_vis rho.
Proof. reflexivity. Qed.

Theorem collapse_on_whichPathProbe (rho : PathState) :
  ps_vis (qp_apply whichPathProbe rho) = 0.
Proof. reflexivity. Qed.

Theorem whichPathProbe_isMax_on_null_pair (rho : PathState) :
  IsMaxMIProbeAt (fun Q => Q = nullProbe \/ Q = whichPathProbe) rho whichPathProbe.
Proof.
  split; [right; reflexivity |].
  intros Q [-> | ->].
  - unfold ProbeStrength. simpl. exact (ps_dist_nn rho).
  - lra.
Qed.

Definition IsMaxProbeIndexAt {I : Type} (family : I -> QuantumProbe) (rho : PathState) (i : I) : Prop :=
  forall j, ProbeStrength (family j) rho <= ProbeStrength (family i) rho.

Fixpoint argmaxList {I : Type} (family : I -> QuantumProbe) (rho : PathState) (d : I) (xs : list I) : I :=
  match xs with
  | nil => d
  | x :: rest =>
      let best := argmaxList family rho d rest in
      if Rle_dec (ProbeStrength (family best) rho) (ProbeStrength (family x) rho)
      then x else best
  end.

Lemma argmaxList_ge_default {I : Type} (family : I -> QuantumProbe) (rho : PathState) (d : I) (xs : list I) :
  ProbeStrength (family d) rho <= ProbeStrength (family (argmaxList family rho d xs)) rho.
Proof.
  induction xs as [| x rest IH]; simpl; [lra |].
  destruct (Rle_dec (ProbeStrength (family (argmaxList family rho d rest)) rho)
                    (ProbeStrength (family x) rho)); lra.
Qed.

Lemma argmaxList_ge_mem {I : Type} (family : I -> QuantumProbe) (rho : PathState) (d : I) (xs : list I) :
  forall j, In j xs ->
  ProbeStrength (family j) rho <= ProbeStrength (family (argmaxList family rho d xs)) rho.
Proof.
  induction xs as [| x rest IH]; intros j Hin; simpl in *.
  - contradiction.
  - destruct (Rle_dec (ProbeStrength (family (argmaxList family rho d rest)) rho)
                      (ProbeStrength (family x) rho)) as [Hle | Hgt].
    + destruct Hin as [-> | Hin]; [lra |].
      specialize (IH j Hin). lra.
    + destruct Hin as [-> | Hin]; [lra |].
      exact (IH j Hin).
Qed.

Theorem exists_maxProbeIndexAt {I : Type} (elems : list I) (hFull : forall j : I, In j elems)
    (d : I) (family : I -> QuantumProbe) (rho : PathState) :
  exists i, IsMaxProbeIndexAt family rho i.
Proof.
  exists (argmaxList family rho d elems).
  intro j. apply argmaxList_ge_mem. apply hFull.
Qed.

Definition argmaxProbeIndexAt {I : Type} (elems : list I) (d : I)
    (family : I -> QuantumProbe) (rho : PathState) : I :=
  argmaxList family rho d elems.

Theorem argmaxProbeIndexAt_spec {I : Type} (elems : list I) (hFull : forall j : I, In j elems)
    (d : I) (family : I -> QuantumProbe) (rho : PathState) :
  IsMaxProbeIndexAt family rho (argmaxProbeIndexAt elems d family rho).
Proof.
  intro j. unfold argmaxProbeIndexAt. apply argmaxList_ge_mem. apply hFull.
Qed.

Inductive Fin2 : Type := F0 | F1.

Definition fin2_elems : list Fin2 := F0 :: F1 :: nil.

Lemma fin2_full : forall j : Fin2, In j fin2_elems.
Proof. destruct j; simpl; auto. Qed.

Definition nullWhichFamily (i : Fin2) : QuantumProbe :=
  match i with
  | F0 => nullProbe
  | F1 => whichPathProbe
  end.

Theorem nullWhichFamily_zero : nullWhichFamily F0 = nullProbe.
Proof. reflexivity. Qed.

Theorem nullWhichFamily_one : nullWhichFamily F1 = whichPathProbe.
Proof. reflexivity. Qed.

Theorem argmax_nullWhichFamily_eq_which_of_pos (rho : PathState) (hpos : 0 < ps_dist rho) :
  argmaxProbeIndexAt fin2_elems F0 nullWhichFamily rho = F1.
Proof.
  pose proof (argmaxProbeIndexAt_spec fin2_elems fin2_full F0 nullWhichFamily rho F1) as Hmax.
  destruct (argmaxProbeIndexAt fin2_elems F0 nullWhichFamily rho) eqn:E.
  - exfalso. unfold ProbeStrength in Hmax. simpl in Hmax. lra.
  - reflexivity.
Qed.

Definition landauerBitEnergy (kB T : R) : R := kB * T * ln 2.

Definition LandauerCostFromProbeStrength (P : QuantumProbe) (rho : PathState) (kB T : R) : R :=
  ProbeStrength P rho * landauerBitEnergy kB T.

Lemma landauerBitEnergy_nonneg (kB T : R) (hkB : 0 <= kB) (hT : 0 <= T) :
  0 <= landauerBitEnergy kB T.
Proof.
  unfold landauerBitEnergy.
  assert (Hln2 : 0 <= ln 2).
  { rewrite <- ln_1. left. apply ln_increasing; lra. }
  apply Rmult_le_pos; [apply Rmult_le_pos; assumption | exact Hln2].
Qed.

Theorem LandauerCostFromProbeStrength_nonneg
    (P : QuantumProbe) (rho : PathState) (kB T : R) (hkB : 0 <= kB) (hT : 0 <= T) :
  0 <= LandauerCostFromProbeStrength P rho kB T.
Proof.
  unfold LandauerCostFromProbeStrength.
  apply Rmult_le_pos; [apply ProbeStrength_nonneg | apply landauerBitEnergy_nonneg; assumption].
Qed.

Theorem LandauerCostFromProbeStrength_le_landauerBitEnergy
    (P : QuantumProbe) (rho : PathState) (kB T : R) (hkB : 0 <= kB) (hT : 0 <= T) :
  LandauerCostFromProbeStrength P rho kB T <= landauerBitEnergy kB T.
Proof.
  unfold LandauerCostFromProbeStrength.
  pose proof (ProbeStrength_le_one P rho).
  pose proof (landauerBitEnergy_nonneg kB T hkB hT).
  nra.
Qed.

Theorem LandauerCostFromProbeStrength_nullProbe (rho : PathState) (kB T : R) :
  LandauerCostFromProbeStrength nullProbe rho kB T = 0.
Proof.
  unfold LandauerCostFromProbeStrength. rewrite nullProbe_strength. ring.
Qed.

Theorem LandauerCostFromProbeStrength_mono
    (P Q : QuantumProbe) (rho : PathState) (kB T : R) (hkB : 0 <= kB) (hT : 0 <= T)
    (hPQ : ProbeStrength Q rho <= ProbeStrength P rho) :
  LandauerCostFromProbeStrength Q rho kB T <= LandauerCostFromProbeStrength P rho kB T.
Proof.
  unfold LandauerCostFromProbeStrength.
  pose proof (landauerBitEnergy_nonneg kB T hkB hT).
  nra.
Qed.

Theorem measurementUpdateWhichPath_info_monotone (rho : PathState) :
  ps_info rho <= ps_info (whichPathApplyState rho).
Proof.
  simpl. pose proof (ps_dist_nn rho). lra.
Qed.

Theorem measurementUpdateWhichPath_visibility_drop (rho : PathState) :
  ps_vis (whichPathApplyState rho) <= ps_vis rho.
Proof.
  simpl. exact (ps_vis_nn rho).
Qed.

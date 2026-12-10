(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)

(* ===================================================================== *)
(*  UMST-Formal-Double-Slit: InformationCostIdentity.v                    *)
(*                                                                        *)
(*  Constructive Coq twin of Lean/InformationCostIdentity.lean (8 thms). *)
(* ===================================================================== *)

From Stdlib Require Import Reals Lra.

Open Scope R_scope.

Definition kBoltzmannSI : R := 1380649 / 10 ^ 29.

Lemma kBoltzmannSI_pos : 0 < kBoltzmannSI.
Proof. unfold kBoltzmannSI. lra. Qed.

Lemma log_two_pos : 0 < ln 2.
Proof. rewrite <- ln_1. apply ln_increasing; lra. Qed.

Definition landauerBitEnergy (T : R) : R := kBoltzmannSI * T * ln 2.

Lemma landauerBitEnergy_nonneg (T : R) (hT : 0 <= T) : 0 <= landauerBitEnergy T.
Proof.
  unfold landauerBitEnergy.
  pose proof kBoltzmannSI_pos as Hk. pose proof log_two_pos as Hl.
  apply Rmult_le_pos; [apply Rmult_le_pos; lra | lra].
Qed.

Lemma landauerBitEnergy_pos (T : R) (hT : 0 < T) : 0 < landauerBitEnergy T.
Proof.
  unfold landauerBitEnergy.
  pose proof kBoltzmannSI_pos as Hk. pose proof log_two_pos as Hl.
  apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; lra | lra].
Qed.

Inductive PathProbe : Type := NullProbe | WhichPath.

Record QubitState := mkQubitState {
  qs_pathBits    : R;
  qs_pathBits_nn : 0 <= qs_pathBits;
  qs_pathBits_le : qs_pathBits <= 1;
}.

Definition pathEntropyBits (rho : QubitState) : R := qs_pathBits rho.

Definition epistemicMIBits (p : PathProbe) (rho : QubitState) : R :=
  match p with
  | NullProbe => 0
  | WhichPath => pathEntropyBits rho
  end.

Definition infoEnergyLowerBound (bits T : R) : R := landauerBitEnergy T * bits.

Definition epistemicLandauerCost (p : PathProbe) (rho : QubitState) (T : R) : R :=
  infoEnergyLowerBound (epistemicMIBits p rho) T.

Definition residualCoherenceCapacity (rho : QubitState) : R := 1 - pathEntropyBits rho.

Definition residualCoherenceFromMIBits (miBits : R) : R := 1 - miBits.

(* ---- All 8 Theorems ---- *)

Theorem residualCoherence_eq_one_minus_epistemic_bits (rho : QubitState) :
  residualCoherenceFromMIBits (epistemicMIBits WhichPath rho) = residualCoherenceCapacity rho.
Proof. reflexivity. Qed.

Theorem epistemic_landauer_as_bit_times_scale (rho : QubitState) (T : R) :
  epistemicLandauerCost WhichPath rho T = landauerBitEnergy T * epistemicMIBits WhichPath rho.
Proof. reflexivity. Qed.

Theorem infoEnergyLowerBound_monotone_bits (b1 b2 T : R) (_hb1 : 0 <= b1) (hle : b1 <= b2)
    (hT : 0 <= T) :
  infoEnergyLowerBound b1 T <= infoEnergyLowerBound b2 T.
Proof.
  unfold infoEnergyLowerBound.
  apply Rmult_le_compat_l; [exact (landauerBitEnergy_nonneg T hT) | exact hle].
Qed.

Theorem epistemic_landauer_monotone_in_probe_bits (p q : PathProbe) (rho sigma : QubitState)
    (T : R) (hT : 0 <= T) (hbits : epistemicMIBits p rho <= epistemicMIBits q sigma) :
  epistemicLandauerCost p rho T <= epistemicLandauerCost q sigma T.
Proof.
  unfold epistemicLandauerCost.
  apply infoEnergyLowerBound_monotone_bits; [| exact hbits | exact hT].
  destruct p; [simpl; lra | exact (qs_pathBits_nn rho)].
Qed.

Theorem landauer_ratio_le_one_minus_residual (rho : QubitState) (T Q : R)
    (hT : 0 < T) (hQ : epistemicLandauerCost WhichPath rho T <= Q) :
  epistemicMIBits WhichPath rho <= Q / landauerBitEnergy T.
Proof.
  pose proof (landauerBitEnergy_pos T hT) as Hden.
  unfold epistemicLandauerCost, infoEnergyLowerBound in hQ.
  apply Rmult_le_reg_l with (r := landauerBitEnergy T); [exact Hden |].
  replace (landauerBitEnergy T * (Q / landauerBitEnergy T)) with Q by (field; lra).
  exact hQ.
Qed.

Theorem one_minus_ratio_le_residualCoherence (rho : QubitState) (T Q : R)
    (hT : 0 < T) (hQ : epistemicLandauerCost WhichPath rho T <= Q) :
  1 - Q / landauerBitEnergy T <= residualCoherenceCapacity rho.
Proof.
  pose proof (landauer_ratio_le_one_minus_residual rho T Q hT hQ) as Hr.
  unfold residualCoherenceCapacity, epistemicMIBits in *.
  lra.
Qed.

Theorem residual_antitone_in_path_bits (b1 b2 : R) (hle : b1 <= b2) :
  1 - b2 <= 1 - b1.
Proof. lra. Qed.

Theorem residualCoherence_antitone_pathEntropyBits (rho sigma : QubitState)
    (hle : pathEntropyBits rho <= pathEntropyBits sigma) :
  residualCoherenceCapacity sigma <= residualCoherenceCapacity rho.
Proof.
  unfold residualCoherenceCapacity.
  exact (residual_antitone_in_path_bits _ _ hle).
Qed.

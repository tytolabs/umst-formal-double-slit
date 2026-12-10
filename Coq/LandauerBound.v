(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)

(* ===================================================================== *)
(*  UMST-Formal-Double-Slit: LandauerBound.v                              *)
(*                                                                        *)
(*  Constructive Coq twin of Lean/LandauerBound.lean (all 19 theorems).  *)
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

Definition infoEnergyLowerBound (bits T : R) : R := landauerBitEnergy T * bits.

Record QubitDiag := mkQubitDiag {
  qd_vn_nats    : R;
  qd_vn_nn      : 0 <= qd_vn_nats;
  qd_vn_le_ln2  : qd_vn_nats <= ln 2;
}.

Record NDiag (n : nat) := mkNDiag {
  nd_vn_nats    : R;
  nd_vn_nn      : 0 <= nd_vn_nats;
  nd_vn_le_lnn  : nd_vn_nats <= ln (INR n);
}.

Definition pathEntropyBits (rho : QubitDiag) : R := qd_vn_nats rho / ln 2.
Definition pathEntropyBits_n (n : nat) (rho : NDiag n) : R := nd_vn_nats n rho / ln 2.
Definition logb2 (x : R) : R := ln x / ln 2.

Definition landauerCostDiagonal (rho : QubitDiag) (T : R) : R :=
  infoEnergyLowerBound (pathEntropyBits rho) T.

Definition landauerCostDiagonal_n (n : nat) (rho : NDiag n) (T : R) : R :=
  infoEnergyLowerBound (pathEntropyBits_n n rho) T.

Definition applyWhichPath (rho : QubitDiag) : QubitDiag := rho.

Definition qubitAsN2 (rho : QubitDiag) : NDiag 2 :=
  mkNDiag 2 (qd_vn_nats rho) (qd_vn_nn rho) (qd_vn_le_ln2 rho).

Definition residualCoherenceCapacity (rho : QubitDiag) : R :=
  1 - pathEntropyBits rho.

Definition residualCoherenceCapacity_n (n : nat) (rho : NDiag n) : R :=
  if Nat.ltb 1 n then 1 - pathEntropyBits_n n rho / logb2 (INR n)
  else 1 - pathEntropyBits_n n rho.

Record ErasureProcessLB (T : R) := mkErasureProcessLB {
  eplb_initial        : QubitDiag;
  eplb_dissipatedHeat : R;
  eplb_secondLaw      : landauerCostDiagonal eplb_initial T <= eplb_dissipatedHeat;
}.

(* ---- All 19 Theorems (log_two_pos proved above = #1) ---- *)

Theorem pathEntropyBits_nonneg (rho : QubitDiag) : 0 <= pathEntropyBits rho.
Proof.
  unfold pathEntropyBits, Rdiv.
  pose proof log_two_pos as Hl. pose proof (qd_vn_nn rho).
  apply Rmult_le_pos; [assumption | left; apply Rinv_0_lt_compat; exact Hl].
Qed.

Theorem pathEntropyBits_le_one (rho : QubitDiag) : pathEntropyBits rho <= 1.
Proof.
  unfold pathEntropyBits.
  pose proof log_two_pos as Hl. pose proof (qd_vn_le_ln2 rho) as Hle.
  apply Rmult_le_reg_r with (r := ln 2); [exact Hl |].
  replace (qd_vn_nats rho / ln 2 * ln 2) with (qd_vn_nats rho) by (field; lra).
  lra.
Qed.

Theorem pathEntropyBits_n_nonneg (n : nat) (rho : NDiag n) : 0 <= pathEntropyBits_n n rho.
Proof.
  unfold pathEntropyBits_n, Rdiv.
  pose proof log_two_pos as Hl. pose proof (nd_vn_nn n rho).
  apply Rmult_le_pos; [assumption | left; apply Rinv_0_lt_compat; exact Hl].
Qed.

Theorem pathEntropyBits_n_le_logb_two (n : nat) (rho : NDiag n) :
  pathEntropyBits_n n rho <= logb2 (INR n).
Proof.
  unfold pathEntropyBits_n, logb2, Rdiv.
  pose proof log_two_pos as Hl. pose proof (nd_vn_le_lnn n rho) as Hle.
  apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact Hl | exact Hle].
Qed.

Theorem landauerCostDiagonal_n_nonneg (n : nat) (rho : NDiag n) (T : R) (hT : 0 <= T) :
  0 <= landauerCostDiagonal_n n rho T.
Proof.
  unfold landauerCostDiagonal_n, infoEnergyLowerBound.
  apply Rmult_le_pos; [exact (landauerBitEnergy_nonneg T hT) | exact (pathEntropyBits_n_nonneg n rho)].
Qed.

Theorem landauerCostDiagonal_n_le_logb_landauerBitEnergy (n : nat) (rho : NDiag n) (T : R)
    (hT : 0 <= T) :
  landauerCostDiagonal_n n rho T <= landauerBitEnergy T * logb2 (INR n).
Proof.
  unfold landauerCostDiagonal_n, infoEnergyLowerBound.
  apply Rmult_le_compat_l; [exact (landauerBitEnergy_nonneg T hT) | exact (pathEntropyBits_n_le_logb_two n rho)].
Qed.

Theorem pathEntropyBits_n_qubit_eq (rho : QubitDiag) :
  pathEntropyBits_n 2 (qubitAsN2 rho) = pathEntropyBits rho.
Proof. reflexivity. Qed.

Theorem landauerCostDiagonal_nonneg (rho : QubitDiag) (T : R) (hT : 0 <= T) :
  0 <= landauerCostDiagonal rho T.
Proof.
  unfold landauerCostDiagonal, infoEnergyLowerBound.
  apply Rmult_le_pos; [exact (landauerBitEnergy_nonneg T hT) | exact (pathEntropyBits_nonneg rho)].
Qed.

Theorem landauerCostDiagonal_le_landauerBitEnergy (rho : QubitDiag) (T : R) (hT : 0 <= T) :
  landauerCostDiagonal rho T <= landauerBitEnergy T.
Proof.
  unfold landauerCostDiagonal, infoEnergyLowerBound.
  pose proof (landauerBitEnergy_nonneg T hT) as Hbe.
  pose proof (pathEntropyBits_le_one rho) as H1.
  nra.
Qed.

Theorem landauerCostDiagonal_whichPathInvariant (rho : QubitDiag) (T : R) :
  landauerCostDiagonal (applyWhichPath rho) T = landauerCostDiagonal rho T.
Proof. reflexivity. Qed.

Theorem landauerCostDiagonal_n_qubit_eq (rho : QubitDiag) (T : R) :
  landauerCostDiagonal_n 2 (qubitAsN2 rho) T = landauerCostDiagonal rho T.
Proof. reflexivity. Qed.

Theorem principle_of_maximal_information_collapse (rho : QubitDiag) :
  0 <= residualCoherenceCapacity rho /\ residualCoherenceCapacity rho <= 1.
Proof.
  unfold residualCoherenceCapacity.
  pose proof (pathEntropyBits_nonneg rho). pose proof (pathEntropyBits_le_one rho).
  lra.
Qed.

Theorem maximal_extraction_collapses_coherence (rho : QubitDiag) (h : pathEntropyBits rho = 1) :
  residualCoherenceCapacity rho = 0.
Proof. unfold residualCoherenceCapacity. lra. Qed.

Theorem null_extraction_preserves_coherence (rho : QubitDiag) (h : pathEntropyBits rho = 0) :
  residualCoherenceCapacity rho = 1.
Proof. unfold residualCoherenceCapacity. lra. Qed.

Theorem principle_of_maximal_information_collapse_n (n : nat) (hn1 : (1 < n)%nat)
    (rho : NDiag n) :
  0 <= residualCoherenceCapacity_n n rho /\ residualCoherenceCapacity_n n rho <= 1.
Proof.
  unfold residualCoherenceCapacity_n.
  assert (Hltb : Nat.ltb 1 n = true) by (apply PeanoNat.Nat.ltb_lt; exact hn1).
  rewrite Hltb.
  assert (H1n : 1 < INR n).
  { replace 1 with (INR 1) by reflexivity. apply lt_INR. exact hn1. }
  assert (Hlnn : 0 < ln (INR n)).
  { rewrite <- ln_1. apply ln_increasing; lra. }
  assert (Hlog : 0 < logb2 (INR n)).
  { unfold logb2. apply Rdiv_lt_0_compat; [exact Hlnn | exact log_two_pos]. }
  pose proof (pathEntropyBits_n_nonneg n rho) as Hnn.
  pose proof (pathEntropyBits_n_le_logb_two n rho) as Hle.
  assert (Hge0 : 0 <= pathEntropyBits_n n rho / logb2 (INR n)).
  { unfold Rdiv. apply Rmult_le_pos; [exact Hnn | left; apply Rinv_0_lt_compat; exact Hlog]. }
  assert (Hle1 : pathEntropyBits_n n rho / logb2 (INR n) <= 1).
  { apply Rmult_le_reg_r with (r := logb2 (INR n)); [exact Hlog |].
    replace (pathEntropyBits_n n rho / logb2 (INR n) * logb2 (INR n))
       with (pathEntropyBits_n n rho) by (field; lra). lra. }
  lra.
Qed.

Theorem residualCoherenceCapacity_n_qubit_eq (rho : QubitDiag) :
  residualCoherenceCapacity_n 2 (qubitAsN2 rho) = residualCoherenceCapacity rho.
Proof.
  unfold residualCoherenceCapacity_n, residualCoherenceCapacity, logb2. simpl.
  unfold pathEntropyBits_n, qubitAsN2, pathEntropyBits. simpl.
  pose proof log_two_pos.
  replace (1 + 1) with 2 by lra.
  field. lra.
Qed.

Theorem landauerCost_eq_bitEnergy_times_extracted (rho : QubitDiag) (T : R) :
  landauerCostDiagonal rho T = landauerBitEnergy T * (1 - residualCoherenceCapacity rho).
Proof.
  unfold landauerCostDiagonal, infoEnergyLowerBound, residualCoherenceCapacity. ring.
Qed.

Theorem erasure_dissipation_nonneg (T : R) (hT : 0 <= T) (proc : ErasureProcessLB T) :
  0 <= eplb_dissipatedHeat T proc.
Proof.
  pose proof (eplb_secondLaw T proc).
  pose proof (landauerCostDiagonal_nonneg (eplb_initial T proc) T hT).
  lra.
Qed.

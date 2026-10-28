(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(** Twin of Lean/EpistemicGalois.lean: at a positive temperature the energy an information requirement needs
    (requiredEnergy, I times the Landauer bit energy k_B T ln 2) and the information an energy budget buys
    (acquirableInfo, E over the bit energy) form a Galois connection, each map is monotone, the two are inverse, and a
    path probe fits an energy budget exactly when its information in bits fits the acquirable bound. Over the
    Landauer bit energy and measurement cost of Coq/KnowingFibreLaw.v; zero Axiom, Parameter or Admitted. *)

From Stdlib Require Import Reals Lra.
From UMSTFormal Require Import DensityStateSpec KnowingFibreLaw.

Open Scope R_scope.

(** The minimum energy of I bits at temperature T (the left adjoint). *)
Definition requiredEnergy (T I : R) : R := I * landauerBitEnergy T.

(** The most bits an energy budget E buys at temperature T (the right adjoint). *)
Definition acquirableInfo (T E : R) : R := E / landauerBitEnergy T.

(** The information a path probe acquires, in bits. *)
Definition epistemicMIBits (p : PathProbe) (rho : DensityMatrix2) : R := EpistemicMI p rho / ln 2.

Lemma landauerBitEnergy_pos (T : R) (hT : 0 < T) : 0 < landauerBitEnergy T.
Proof.
  unfold landauerBitEnergy. pose proof kB_pos. pose proof ln2_pos.
  apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat|]; assumption.
Qed.

Lemma landauerBitEnergy_nonneg (T : R) (hT : 0 <= T) : 0 <= landauerBitEnergy T.
Proof.
  unfold landauerBitEnergy. pose proof kB_pos. pose proof ln2_pos.
  apply Rmult_le_pos; [apply Rmult_le_pos|]; lra.
Qed.

Theorem requiredEnergy_mono (T : R) (hT : 0 <= T) (I1 I2 : R) (h : I1 <= I2) :
  requiredEnergy T I1 <= requiredEnergy T I2.
Proof. unfold requiredEnergy. apply Rmult_le_compat_r; [apply landauerBitEnergy_nonneg|]; assumption. Qed.

Theorem acquirableInfo_mono (T : R) (hT : 0 < T) (E1 E2 : R) (h : E1 <= E2) :
  acquirableInfo T E1 <= acquirableInfo T E2.
Proof.
  unfold acquirableInfo, Rdiv. apply Rmult_le_compat_r; [|assumption].
  apply Rlt_le, Rinv_0_lt_compat, landauerBitEnergy_pos, hT.
Qed.

Theorem landauer_galois_connection (T : R) (hT : 0 < T) (I E : R) :
  requiredEnergy T I <= E <-> I <= acquirableInfo T E.
Proof.
  unfold requiredEnergy, acquirableInfo. pose proof (landauerBitEnergy_pos T hT) as hb.
  split; intro h.
  - apply (Rmult_le_reg_r (landauerBitEnergy T)); [exact hb|].
    replace (E / landauerBitEnergy T * landauerBitEnergy T) with E by (field; lra). exact h.
  - apply Rle_trans with (E / landauerBitEnergy T * landauerBitEnergy T).
    + apply Rmult_le_compat_r; lra.
    + right. field. lra.
Qed.

Theorem requiredEnergy_acquirableInfo (T E : R) (hT : 0 < T) : requiredEnergy T (acquirableInfo T E) = E.
Proof. unfold requiredEnergy, acquirableInfo. pose proof (landauerBitEnergy_pos T hT). field. lra. Qed.

Theorem acquirableInfo_requiredEnergy (T I : R) (hT : 0 < T) : acquirableInfo T (requiredEnergy T I) = I.
Proof. unfold requiredEnergy, acquirableInfo. pose proof (landauerBitEnergy_pos T hT). field. lra. Qed.

Theorem probe_budget_iff_info_bound (p : PathProbe) (rho : DensityMatrix2) (T E : R) (hT : 0 < T) :
  measurementCost p rho T <= E <-> epistemicMIBits p rho <= acquirableInfo T E.
Proof.
  replace (measurementCost p rho T) with (requiredEnergy T (epistemicMIBits p rho))
    by (unfold measurementCost, requiredEnergy, epistemicMIBits; ring).
  apply landauer_galois_connection, hT.
Qed.

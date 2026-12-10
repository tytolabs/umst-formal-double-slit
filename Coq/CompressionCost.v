(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)

(* ================================================================== *)
(*  UMST-Formal-Double-Slit: CompressionCost.v                         *)
(*                                                                     *)
(*  Coq twin of Lean/CompressionCost.lean:                             *)
(*    - shannonEntropy_uniform                                         *)
(*    - compressionEntropyDrop                                         *)
(*    - compressionBoundSI                                             *)
(*    - floorBits_le_entropy                                           *)
(*    - floorBitsCost_le_work                                          *)
(*    - floorBits_pow_two                                              *)
(* ================================================================== *)

From Stdlib Require Import Reals Lra RIneq Rpower Nat PeanoNat Lia.

Open Scope R_scope.

Definition shannonEntropyUniform (N : nat) : R :=
  INR N * (- (1 / INR N) * ln (1 / INR N)).

Definition diracEntropy : R := 0.

Definition eraseSecondLawSI (kB T deltaS W : R) : Prop :=
  deltaS <= W / (kB * T).

Lemma pow2_pos : forall k : nat, (0 < 2 ^ k)%nat.
Proof. induction k; simpl; lia. Qed.

Lemma ln_pow2 : forall b : nat, ln (INR (2 ^ b)) = INR b * ln 2.
Proof.
  induction b as [| b IHb].
  - simpl. rewrite ln_1. lra.
  - rewrite Nat.pow_succ_r', mult_INR.
    replace (INR 2) with 2 by (simpl; lra).
    rewrite S_INR.
    assert (Hpos : 0 < INR (2 ^ b)) by (apply lt_0_INR, pow2_pos).
    rewrite (ln_mult 2 (INR (2 ^ b)) ltac:(lra) Hpos).
    rewrite IHb. lra.
Qed.

Theorem shannonEntropy_uniform (N : nat) (hN : (0 < N)%nat) :
  shannonEntropyUniform N = ln (INR N).
Proof.
  unfold shannonEntropyUniform.
  assert (Hpos : 0 < INR N) by (apply lt_0_INR; exact hN).
  replace (1 / INR N) with (/ INR N) by (field; lra).
  rewrite ln_Rinv by exact Hpos.
  field; lra.
Qed.

Theorem compressionEntropyDrop (N : nat) (hN : (0 < N)%nat) :
  shannonEntropyUniform N - diracEntropy = ln (INR N).
Proof.
  rewrite shannonEntropy_uniform by exact hN.
  unfold diracEntropy. lra.
Qed.

Theorem compressionBoundSI (N : nat) (kB T W : R)
    (hkB : 0 < kB) (hT : 0 < T)
    (h : eraseSecondLawSI kB T (ln (INR N)) W) :
  kB * T * ln (INR N) <= W.
Proof.
  unfold eraseSecondLawSI in h.
  assert (HkT : 0 < kB * T) by nra.
  apply Rmult_le_compat_l with (r := kB * T) in h; [| lra].
  replace (kB * T * (W / (kB * T))) with W in h by (field; lra).
  exact h.
Qed.

Theorem floorBits_le_entropy (N : nat) (hN : (0 < N)%nat) :
  INR (Nat.log2 N) * ln 2 <= ln (INR N).
Proof.
  rewrite <- ln_pow2.
  destruct (Nat.log2_spec N hN) as [Hle _].
  assert (Hpos : 0 < INR (2 ^ Nat.log2 N)) by (apply lt_0_INR, pow2_pos).
  assert (HleR : INR (2 ^ Nat.log2 N) <= INR N) by (apply le_INR; exact Hle).
  destruct HleR as [Hlt | Heq].
  - left. apply ln_increasing; [exact Hpos | exact Hlt].
  - rewrite Heq. right. reflexivity.
Qed.

Theorem floorBitsCost_le_work (N : nat) (hN : (0 < N)%nat)
    (kB T W : R) (hkB : 0 < kB) (hT : 0 < T)
    (h : eraseSecondLawSI kB T (ln (INR N)) W) :
  INR (Nat.log2 N) * (kB * T * ln 2) <= W.
Proof.
  pose proof (compressionBoundSI N kB T W hkB hT h) as Hbound.
  pose proof (floorBits_le_entropy N hN) as Hfloor.
  assert (HkT : 0 < kB * T) by nra.
  assert (Hmul : (kB * T) * (INR (Nat.log2 N) * ln 2) <= (kB * T) * ln (INR N))
    by (apply Rmult_le_compat_l; lra).
  lra.
Qed.

Theorem floorBits_pow_two (b : nat) :
  INR (Nat.log2 (2 ^ b)) * ln 2 = ln (INR (2 ^ b)).
Proof.
  rewrite Nat.log2_pow2 by lia.
  symmetry. apply ln_pow2.
Qed.

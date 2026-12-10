(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)

(* ===================================================================== *)
(*  UMST-Formal-Double-Slit: ErasureChannel.v                             *)
(*                                                                        *)
(*  Constructive Coq twin of Lean/ErasureChannel.lean (all 26 theorems). *)
(* ===================================================================== *)

From Stdlib Require Import Reals Lra.

Open Scope R_scope.

Record Mat2 := mkMat2 {
  m00 : R; m01 : R;
  m10 : R; m11 : R;
}.

Definition matT (A : Mat2) : Mat2 := mkMat2 (m00 A) (m10 A) (m01 A) (m11 A).

Definition matMul (A B : Mat2) : Mat2 :=
  mkMat2
    (m00 A * m00 B + m01 A * m10 B) (m00 A * m01 B + m01 A * m11 B)
    (m10 A * m00 B + m11 A * m10 B) (m10 A * m01 B + m11 A * m11 B).

Definition matAdd (A B : Mat2) : Mat2 :=
  mkMat2 (m00 A + m00 B) (m01 A + m01 B) (m10 A + m10 B) (m11 A + m11 B).

Definition matEye : Mat2 := mkMat2 1 0 0 1.
Definition matTrace (A : Mat2) : R := m00 A + m11 A.
Definition matDet (A : Mat2) : R := m00 A * m11 A - m01 A * m10 A.

Definition resetK0 : Mat2 := mkMat2 1 0 0 0.
Definition resetK1 : Mat2 := mkMat2 0 1 0 0.
Definition rhoZeroCarrier : Mat2 := mkMat2 1 0 0 0.

Definition resetMap (rho : Mat2) : Mat2 :=
  matAdd (matMul (matMul resetK0 rho) (matT resetK0))
         (matMul (matMul resetK1 rho) (matT resetK1)).

Definition matEntry (A : Mat2) (a b : bool) : R :=
  match a, b with
  | false, false => m00 A
  | false, true  => m01 A
  | true,  false => m10 A
  | true,  true  => m11 A
  end.

Definition posSemidef2 (A : Mat2) : Prop :=
  0 <= m00 A /\ 0 <= m11 A /\ 0 <= matDet A.

Record DensityMatrix2 := mkDM2 {
  dm_carrier : Mat2;
  dm_psd     : posSemidef2 dm_carrier;
  dm_tr1     : matTrace dm_carrier = 1;
}.

Definition negMulLog (x : R) : R :=
  match Rle_dec x 0 with
  | left _  => 0
  | right _ => - x * ln x
  end.

Definition vonNeumannDiagonal (rho : DensityMatrix2) : R :=
  negMulLog (m00 (dm_carrier rho)) + negMulLog (m11 (dm_carrier rho)).

Lemma log_two_pos : 0 < ln 2.
Proof. rewrite <- ln_1. apply ln_increasing; lra. Qed.

Definition pathEntropyBits (rho : DensityMatrix2) : R :=
  vonNeumannDiagonal rho / ln 2.

Definition kBoltzmannSI : R := 1380649 / 10 ^ 29.
Definition landauerBitEnergy (T : R) : R := kBoltzmannSI * T * ln 2.
Definition landauerCostDiagonal (rho : DensityMatrix2) (T : R) : R :=
  landauerBitEnergy T * pathEntropyBits rho.

Definition vonNeumannEntropy (rho : DensityMatrix2) : R :=
  if Req_EM_T (matDet (dm_carrier rho)) 0 then 0 else vonNeumannDiagonal rho.

(* ---- Theorems 1-14: Kraus algebra, TP, reset output ---- *)

Theorem resetK0_conjTranspose : matT resetK0 = mkMat2 1 0 0 0.
Proof. reflexivity. Qed.

Theorem resetK1_conjTranspose : matT resetK1 = mkMat2 0 0 1 0.
Proof. reflexivity. Qed.

Theorem resetK0_conj_mul : matMul (matT resetK0) resetK0 = mkMat2 1 0 0 0.
Proof. unfold matMul, matT, resetK0. simpl. f_equal; ring. Qed.

Theorem resetK1_conj_mul : matMul (matT resetK1) resetK1 = mkMat2 0 0 0 1.
Proof. unfold matMul, matT, resetK1. simpl. f_equal; ring. Qed.

Theorem resetChannel_tp_aux :
  matAdd (matMul (matT resetK0) resetK0) (matMul (matT resetK1) resetK1) = matEye.
Proof.
  rewrite resetK0_conj_mul, resetK1_conj_mul.
  unfold matAdd, matEye. simpl. f_equal; ring.
Qed.

Theorem resetChannel_tp :
  matAdd (matMul (matT resetK0) resetK0) (matMul (matT resetK1) resetK1) = matEye.
Proof. exact resetChannel_tp_aux. Qed.

Theorem resetChannel_map_entry (rho : Mat2) (a b : bool) :
  matEntry (resetMap rho) a b =
    if andb (negb a) (negb b) then m00 rho + m11 rho else 0.
Proof.
  destruct a, b; unfold resetMap, matAdd, matMul, matT, resetK0, resetK1, matEntry; simpl; ring.
Qed.

Theorem rhoZeroCarrier_posSemidef : posSemidef2 rhoZeroCarrier.
Proof. unfold posSemidef2, matDet, rhoZeroCarrier. simpl. lra. Qed.

Theorem rhoZeroCarrier_trace_one : matTrace rhoZeroCarrier = 1.
Proof. unfold matTrace, rhoZeroCarrier. simpl. lra. Qed.

Definition resetOutputState : DensityMatrix2 :=
  mkDM2 rhoZeroCarrier rhoZeroCarrier_posSemidef rhoZeroCarrier_trace_one.

Definition rhoZero : DensityMatrix2 := resetOutputState.

Definition rhoPlusCarrier : Mat2 := mkMat2 (/ 2) (/ 2) (/ 2) (/ 2).

Lemma rhoPlus_psd : posSemidef2 rhoPlusCarrier.
Proof. unfold posSemidef2, matDet, rhoPlusCarrier. simpl. lra. Qed.

Lemma rhoPlus_tr1 : matTrace rhoPlusCarrier = 1.
Proof. unfold matTrace, rhoPlusCarrier. simpl. lra. Qed.

Definition rhoPlus : DensityMatrix2 := mkDM2 rhoPlusCarrier rhoPlus_psd rhoPlus_tr1.

Theorem resetChannel_output_eq_rhoZero_carrier (rho : DensityMatrix2) :
  resetMap (dm_carrier rho) = rhoZeroCarrier.
Proof.
  pose proof (dm_tr1 rho) as Htr.
  unfold matTrace in Htr.
  unfold resetMap, matAdd, matMul, matT, resetK0, resetK1, rhoZeroCarrier. simpl.
  f_equal; lra.
Qed.

Definition resetApply (rho : DensityMatrix2) : DensityMatrix2 := resetOutputState.

Theorem resetChannel_output_eq_rhoZero (rho : DensityMatrix2) :
  resetApply rho = resetOutputState.
Proof. reflexivity. Qed.

(* ---- Theorems 15-23: Entropy & von Neumann ---- *)

Theorem resetOutputState_diag_0 : m00 (dm_carrier resetOutputState) = 1.
Proof. reflexivity. Qed.

Theorem resetOutputState_diag_1 : m11 (dm_carrier resetOutputState) = 0.
Proof. reflexivity. Qed.

Theorem resetChannel_entropy_zero (rho : DensityMatrix2) :
  vonNeumannDiagonal (resetApply rho) = 0.
Proof.
  unfold resetApply, vonNeumannDiagonal, resetOutputState, rhoZeroCarrier, negMulLog. simpl.
  destruct (Rle_dec 1 0); [lra |].
  destruct (Rle_dec 0 0); [| lra].
  rewrite ln_1. ring.
Qed.

Theorem resetChannel_pathEntropyBits_zero (rho : DensityMatrix2) :
  pathEntropyBits (resetApply rho) = 0.
Proof.
  unfold pathEntropyBits. rewrite resetChannel_entropy_zero. lra.
Qed.

Theorem resetChannel_landauerCost_zero (rho : DensityMatrix2) (T : R) :
  landauerCostDiagonal (resetApply rho) T = 0.
Proof.
  unfold landauerCostDiagonal. rewrite resetChannel_pathEntropyBits_zero. ring.
Qed.

Theorem resetOutputState_eq_rhoZero : resetOutputState = rhoZero.
Proof. reflexivity. Qed.

Theorem rhoZero_carrier_det_eq_zero : matDet (dm_carrier rhoZero) = 0.
Proof. unfold matDet, rhoZero, resetOutputState, rhoZeroCarrier. simpl. ring. Qed.

Theorem vonNeumannEntropy_rhoZero : vonNeumannEntropy rhoZero = 0.
Proof.
  unfold vonNeumannEntropy.
  destruct (Req_EM_T (matDet (dm_carrier rhoZero)) 0) as [_ | Hneq]; [reflexivity |].
  exfalso. apply Hneq. exact rhoZero_carrier_det_eq_zero.
Qed.

Theorem resetChannel_output_vonNeumannEntropy_zero (rho : DensityMatrix2) :
  vonNeumannEntropy (resetApply rho) = 0.
Proof. exact vonNeumannEntropy_rhoZero. Qed.

Theorem resetChannel_diagonal_entropy_drop (rho : DensityMatrix2) :
  vonNeumannDiagonal rho - vonNeumannDiagonal (resetApply rho) = pathEntropyBits rho * ln 2.
Proof.
  rewrite resetChannel_entropy_zero, Rminus_0_r.
  unfold pathEntropyBits. pose proof log_two_pos. field. lra.
Qed.

Lemma rhoPlus_diag_entropy : vonNeumannDiagonal rhoPlus = ln 2.
Proof.
  unfold vonNeumannDiagonal, rhoPlus, rhoPlusCarrier, negMulLog. simpl.
  destruct (Rle_dec (/ 2) 0); [lra |].
  rewrite ln_Rinv by lra. lra.
Qed.

Lemma rhoPlus_pathBits : pathEntropyBits rhoPlus = 1.
Proof.
  unfold pathEntropyBits. rewrite rhoPlus_diag_entropy. pose proof log_two_pos. field. lra.
Qed.

Theorem resetChannel_diagonal_entropy_drop_rhoPlus_eq_log_two :
  vonNeumannDiagonal rhoPlus - vonNeumannDiagonal (resetApply rhoPlus) = ln 2.
Proof.
  rewrite resetChannel_diagonal_entropy_drop, rhoPlus_pathBits. ring.
Qed.

Theorem resetChannel_pathEntropyBits_drop_rhoPlus_eq_one :
  pathEntropyBits rhoPlus - pathEntropyBits (resetApply rhoPlus) = 1.
Proof.
  rewrite resetChannel_pathEntropyBits_zero, rhoPlus_pathBits. ring.
Qed.

(* ---- Theorems 24-26: Ideal reset erasure ---- *)

Record ErasureProcess (T : R) := mkErasureProcess {
  ep_initial        : DensityMatrix2;
  ep_dissipatedHeat : R;
  ep_secondLaw      : landauerCostDiagonal ep_initial T <= ep_dissipatedHeat;
}.

Definition idealResetErasure (rho : DensityMatrix2) (T : R) : ErasureProcess T :=
  mkErasureProcess T rho (landauerCostDiagonal rho T) (Rle_refl _).

Theorem idealResetErasure_saturates (rho : DensityMatrix2) (T : R) :
  ep_dissipatedHeat T (idealResetErasure rho T) = landauerCostDiagonal rho T.
Proof. reflexivity. Qed.

Theorem idealResetErasure_saturationQuality (rho : DensityMatrix2) (T : R) :
  ep_dissipatedHeat T (idealResetErasure rho T) - landauerCostDiagonal (resetApply rho) T =
    landauerCostDiagonal rho T.
Proof.
  rewrite idealResetErasure_saturates, resetChannel_landauerCost_zero. ring.
Qed.

Theorem idealResetErasure_rhoPlus_dissipation_eq_landauerBitEnergy (T : R) :
  ep_dissipatedHeat T (idealResetErasure rhoPlus T) = landauerBitEnergy T.
Proof.
  rewrite idealResetErasure_saturates. unfold landauerCostDiagonal.
  rewrite rhoPlus_pathBits. ring.
Qed.

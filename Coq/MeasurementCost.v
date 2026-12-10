(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)

(* ===================================================================== *)
(*  UMST-Formal-Double-Slit: MeasurementCost.v                            *)
(*                                                                        *)
(*  Constructive Coq twin of Lean/MeasurementCost.lean (all 10 theorems).*)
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

Inductive PathProbe : Type := NullProbe | WhichPath.

Record QubitState := mkQubitState {
  qs_pathBits    : R;
  qs_pathBits_nn : 0 <= qs_pathBits;
  qs_pathBits_le : qs_pathBits <= 1;
}.

Definition applyWhichPathChannel (rho : QubitState) : QubitState := rho.

Definition landauerCostDiagonal (rho : QubitState) (T : R) : R :=
  landauerBitEnergy T * qs_pathBits rho.

Definition measurementCost (p : PathProbe) (rho : QubitState) (T : R) : R :=
  match p with
  | NullProbe => 0
  | WhichPath => landauerCostDiagonal rho T
  end.

Fixpoint historyCost (probes : nat -> PathProbe) (rho : nat -> QubitState) (n : nat) (T : R) : R :=
  match n with
  | O => 0
  | S k => historyCost probes rho k T + measurementCost (probes k) (rho k) T
  end.

Fixpoint whichPathRollout (rho : QubitState) (k : nat) : QubitState :=
  match k with
  | O => rho
  | S j => applyWhichPathChannel (whichPathRollout rho j)
  end.

(* ---- All 10 Theorems ---- *)

Theorem measurementCost_nonneg (p : PathProbe) (rho : QubitState) (T : R) (hT : 0 <= T) :
  0 <= measurementCost p rho T.
Proof.
  destruct p; [simpl; lra |].
  unfold measurementCost, landauerCostDiagonal.
  apply Rmult_le_pos; [exact (landauerBitEnergy_nonneg T hT) | exact (qs_pathBits_nn rho)].
Qed.

Theorem measurementCost_null (rho : QubitState) (T : R) :
  measurementCost NullProbe rho T = 0.
Proof. reflexivity. Qed.

Theorem measurementCost_whichPath (rho : QubitState) (T : R) :
  measurementCost WhichPath rho T = landauerCostDiagonal rho T.
Proof. reflexivity. Qed.

Theorem measurementCost_le_landauerBitEnergy (p : PathProbe) (rho : QubitState) (T : R)
    (hT : 0 <= T) :
  measurementCost p rho T <= landauerBitEnergy T.
Proof.
  pose proof (landauerBitEnergy_nonneg T hT) as Hbe.
  destruct p; [exact Hbe |].
  unfold measurementCost, landauerCostDiagonal.
  pose proof (qs_pathBits_le rho) as Hle.
  nra.
Qed.

Theorem measurementCost_whichPath_channel_invariant (rho : QubitState) (T : R) :
  measurementCost WhichPath (applyWhichPathChannel rho) T = measurementCost WhichPath rho T.
Proof. reflexivity. Qed.

Theorem historyCost_nonneg (probes : nat -> PathProbe) (rho : nat -> QubitState) (n : nat)
    (T : R) (hT : 0 <= T) :
  0 <= historyCost probes rho n T.
Proof.
  induction n as [| k IH]; simpl; [lra |].
  pose proof (measurementCost_nonneg (probes k) (rho k) T hT).
  lra.
Qed.

Theorem historyCost_le (probes : nat -> PathProbe) (rho : nat -> QubitState) (n : nat)
    (T : R) (hT : 0 <= T) :
  historyCost probes rho n T <= INR n * landauerBitEnergy T.
Proof.
  induction n as [| k IH]; simpl; [lra |].
  pose proof (measurementCost_le_landauerBitEnergy (probes k) (rho k) T hT) as Hk.
  destruct k; simpl in *; lra.
Qed.

Theorem historyCost_null (rho : nat -> QubitState) (n : nat) (T : R) :
  historyCost (fun _ => NullProbe) rho n T = 0.
Proof.
  induction n as [| k IH]; simpl; [reflexivity | rewrite IH; lra].
Qed.

Theorem measurementCost_whichPathRollout (rho : QubitState) (T : R) (k : nat) :
  measurementCost WhichPath (whichPathRollout rho k) T = measurementCost WhichPath rho T.
Proof.
  induction k as [| j IH]; simpl; [reflexivity | exact IH].
Qed.

Theorem historyCost_whichPath_repeat (rho : QubitState) (n : nat) (T : R) :
  historyCost (fun _ => WhichPath) (whichPathRollout rho) n T =
    INR n * measurementCost WhichPath rho T.
Proof.
  induction n as [| k IH]; simpl; [lra |].
  rewrite IH, measurementCost_whichPathRollout.
  destruct k; simpl; lra.
Qed.

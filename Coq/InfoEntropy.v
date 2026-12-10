(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)

(* ===================================================================== *)
(*  UMST-Formal-Double-Slit: InfoEntropy.v                                *)
(*                                                                        *)
(*  Constructive Coq twin of Lean/InfoEntropy.lean (all 15 theorems).    *)
(* ===================================================================== *)

From Stdlib Require Import Reals Lra List.
Import ListNotations.

Open Scope R_scope.

Definition negMulLog (x : R) : R :=
  match Rle_dec x 0 with
  | left _  => 0
  | right _ => - x * ln x
  end.

Lemma negMulLog_nonneg (x : R) (h0 : 0 <= x) (h1 : x <= 1) : 0 <= negMulLog x.
Proof.
  unfold negMulLog. destruct (Rle_dec x 0) as [Hle | Hgt]; [lra |].
  assert (Hx : 0 < x) by lra.
  assert (Hln : ln x <= 0).
  { rewrite <- ln_1. destruct (Req_dec x 1) as [-> | Hneq]; [lra |].
    left. apply ln_increasing; lra. }
  nra.
Qed.

Lemma ln_le_sub_one (u : R) (hu : 0 < u) : ln u <= u - 1.
Proof.
  pose proof (exp_ineq1_le (ln u)) as H.
  rewrite exp_ln in H by exact hu. lra.
Qed.

Lemma negMulLog_le_binary (p : R) : negMulLog p + negMulLog (1 - p) <= ln 2.
Proof.
  unfold negMulLog.
  destruct (Rle_dec p 0) as [Hp0 | Hp0];
  destruct (Rle_dec (1 - p) 0) as [Hp1 | Hp1].
  - lra.
  - assert (Hln2 : 0 < ln 2) by (rewrite <- ln_1; apply ln_increasing; lra).
    assert (H1p : 1 <= 1 - p) by lra.
    assert (Hln : 0 <= ln (1 - p)).
    { rewrite <- ln_1. destruct (Req_dec (1 - p) 1) as [-> | Hneq]; [lra |].
      left. apply ln_increasing; lra. }
    nra.
  - assert (Hln2 : 0 < ln 2) by (rewrite <- ln_1; apply ln_increasing; lra).
    assert (Hp : 1 <= p) by lra.
    assert (Hln : 0 <= ln p).
    { rewrite <- ln_1. destruct (Req_dec p 1) as [-> | Hneq]; [lra |].
      left. apply ln_increasing; lra. }
    nra.
  - assert (Hposp : 0 < p) by lra.
    assert (Hposq : 0 < 1 - p) by lra.
    pose proof (ln_le_sub_one (/ (2 * p)) ltac:(apply Rinv_0_lt_compat; lra)) as H1.
    pose proof (ln_le_sub_one (/ (2 * (1 - p))) ltac:(apply Rinv_0_lt_compat; lra)) as H2.
    rewrite ln_Rinv in H1 by lra.
    rewrite ln_Rinv in H2 by lra.
    rewrite ln_mult in H1 by lra.
    rewrite ln_mult in H2 by lra.
    assert (Hm1 : p * (- (ln 2 + ln p)) <= p * (/ (2 * p) - 1))
      by (apply Rmult_le_compat_l; lra).
    assert (Hm2 : (1 - p) * (- (ln 2 + ln (1 - p))) <= (1 - p) * (/ (2 * (1 - p)) - 1))
      by (apply Rmult_le_compat_l; lra).
    replace (p * (/ (2 * p) - 1)) with (/ 2 - p) in Hm1 by (field; lra).
    replace ((1 - p) * (/ (2 * (1 - p)) - 1)) with (/ 2 - (1 - p)) in Hm2 by (field; lra).
    lra.
Qed.

Definition shannonBinary (p : R) : R := negMulLog p + negMulLog (1 - p).
Definition binEntropy (p : R) : R := shannonBinary p.

Record QubitStateIE := mkQSIE {
  qs_p0   : R;
  qs_p1   : R;
  qs_p0nn : 0 <= qs_p0;
  qs_p1nn : 0 <= qs_p1;
  qs_sum1 : qs_p0 + qs_p1 = 1;
}.

Definition pathWeight (rho : QubitStateIE) (i : bool) : R :=
  if i then qs_p1 rho else qs_p0 rho.

Definition applyWhichPathIE (rho : QubitStateIE) : QubitStateIE := rho.

Definition vonNeumannDiagonal (rho : QubitStateIE) : R := shannonBinary (pathWeight rho false).

Record NStateIE := mkNSIE {
  ns_diags  : list R;
  ns_bounds : Forall (fun d => 0 <= d /\ d <= 1) ns_diags;
}.

Definition vonNeumannDiagonal_n (rho : NStateIE) : R :=
  fold_right Rplus 0 (map negMulLog (ns_diags rho)).

Definition qubitAsNState (rho : QubitStateIE) : NStateIE.
Proof.
  refine (mkNSIE [qs_p0 rho; qs_p1 rho] _).
  pose proof (qs_p0nn rho). pose proof (qs_p1nn rho). pose proof (qs_sum1 rho).
  constructor; [lra | constructor; [lra | constructor]].
Defined.

Definition quantumMutualInfo_diagonal (rho : QubitStateIE) : R := vonNeumannDiagonal rho.
Definition quantumMutualInfo_diagonal_n (rho : NStateIE) : R := vonNeumannDiagonal_n rho.

(* ---- All 15 Theorems ---- *)

Theorem shannonBinary_eq_binEntropy (p : R) : shannonBinary p = binEntropy p.
Proof. reflexivity. Qed.

Theorem shannonBinary_le_log_two (p : R) : shannonBinary p <= ln 2.
Proof. exact (negMulLog_le_binary p). Qed.

Theorem shannonBinary_symm (p : R) : shannonBinary p = shannonBinary (1 - p).
Proof.
  unfold shannonBinary. replace (1 - (1 - p)) with p by ring. ring.
Qed.

Theorem pathWeight_le_one (rho : QubitStateIE) (i : bool) : pathWeight rho i <= 1.
Proof.
  pose proof (qs_p0nn rho). pose proof (qs_p1nn rho). pose proof (qs_sum1 rho).
  destruct i; simpl; lra.
Qed.

Theorem vonNeumannDiagonal_eq_shannon_path1 (rho : QubitStateIE) :
  vonNeumannDiagonal rho = shannonBinary (pathWeight rho true).
Proof.
  unfold vonNeumannDiagonal, pathWeight. simpl.
  pose proof (qs_sum1 rho) as Hs.
  replace (qs_p0 rho) with (1 - qs_p1 rho) by lra.
  symmetry. exact (shannonBinary_symm (qs_p1 rho)).
Qed.

Theorem vonNeumannDiagonal_nonneg (rho : QubitStateIE) : 0 <= vonNeumannDiagonal rho.
Proof.
  unfold vonNeumannDiagonal, shannonBinary, pathWeight. simpl.
  pose proof (qs_p0nn rho). pose proof (qs_p1nn rho). pose proof (qs_sum1 rho).
  pose proof (negMulLog_nonneg (qs_p0 rho) ltac:(lra) ltac:(lra)).
  pose proof (negMulLog_nonneg (1 - qs_p0 rho) ltac:(lra) ltac:(lra)).
  lra.
Qed.

Theorem vonNeumannDiagonal_n_nonneg (rho : NStateIE) : 0 <= vonNeumannDiagonal_n rho.
Proof.
  unfold vonNeumannDiagonal_n.
  induction (ns_bounds rho) as [| d rest [Hd0 Hd1] _ IH]; simpl; [lra |].
  pose proof (negMulLog_nonneg d Hd0 Hd1). lra.
Qed.

Theorem vonNeumannDiagonal_n_eq_vonNeumannDiagonal (rho : QubitStateIE) :
  vonNeumannDiagonal_n (qubitAsNState rho) = vonNeumannDiagonal rho.
Proof.
  unfold vonNeumannDiagonal_n, qubitAsNState, vonNeumannDiagonal, shannonBinary, pathWeight. simpl.
  pose proof (qs_sum1 rho) as Hs.
  replace (qs_p1 rho) with (1 - qs_p0 rho) by lra. ring.
Qed.

Theorem vonNeumannDiagonal_le_log_two (rho : QubitStateIE) : vonNeumannDiagonal rho <= ln 2.
Proof. exact (shannonBinary_le_log_two (pathWeight rho false)). Qed.

Theorem vonNeumannDiagonal_whichPath_apply (rho : QubitStateIE) :
  vonNeumannDiagonal (applyWhichPathIE rho) = vonNeumannDiagonal rho.
Proof. reflexivity. Qed.

Theorem quantumMutualInfo_diagonal_nonneg (rho : QubitStateIE) :
  0 <= quantumMutualInfo_diagonal rho.
Proof. exact (vonNeumannDiagonal_nonneg rho). Qed.

Theorem quantumMutualInfo_diagonal_le_log_two (rho : QubitStateIE) :
  quantumMutualInfo_diagonal rho <= ln 2.
Proof. exact (vonNeumannDiagonal_le_log_two rho). Qed.

Theorem quantumMutualInfo_diagonal_whichPath (rho : QubitStateIE) :
  quantumMutualInfo_diagonal (applyWhichPathIE rho) = quantumMutualInfo_diagonal rho.
Proof. reflexivity. Qed.

Theorem quantumMutualInfo_diagonal_n_nonneg (rho : NStateIE) :
  0 <= quantumMutualInfo_diagonal_n rho.
Proof. exact (vonNeumannDiagonal_n_nonneg rho). Qed.

Theorem quantumMutualInfo_diagonal_n_qubit_eq (rho : QubitStateIE) :
  quantumMutualInfo_diagonal_n (qubitAsNState rho) = quantumMutualInfo_diagonal rho.
Proof. exact (vonNeumannDiagonal_n_eq_vonNeumannDiagonal rho). Qed.

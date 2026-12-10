(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)

(* ================================================================== *)
(*  UMST-Formal-Double-Slit: EpistemicTraceDrivenCalibrationWitness.v  *)
(*                                                                     *)
(*  Constructive Coq twin of                                           *)
(*  Lean/EpistemicTraceDrivenCalibrationWitness.lean (2 theorems).     *)
(* ================================================================== *)

From Stdlib Require Import Reals Lra RIneq.

Open Scope R_scope.

Record SolverCalibration := mkSolverCalibration {
  sc_epsMIAgg     : R;
  sc_epsCostAgg   : R;
  sc_epsMI_nn     : 0 <= sc_epsMIAgg;
  sc_epsCost_nn   : 0 <= sc_epsCostAgg;
}.

Record TraceCalibrationWitnessAt (cal : SolverCalibration) := mkTraceCalibrationWitnessAt {
  tcw_aggMI   : R;
  tcw_aggCost : R;
  tcw_cumMI   : R;
  tcw_cumCost : R;
  tcw_hMI     : Rabs (tcw_aggMI - tcw_cumMI) <= sc_epsMIAgg cal;
  tcw_hCost   : Rabs (tcw_aggCost - tcw_cumCost) <= sc_epsCostAgg cal;
}.

Definition traceUtility (mi cost bitE lam : R) : R :=
  mi - lam * (cost / bitE).

Definition utilityApproxBound (epsMI epsCost bitE lam : R) : R :=
  epsMI + Rabs lam * epsCost / bitE.

Theorem traceCalibrationWitnessAt_utility_diff_le
    (cal : SolverCalibration) (w : TraceCalibrationWitnessAt cal)
    (bitE lam : R) (hbitE : 0 < bitE) :
  Rabs (traceUtility (tcw_aggMI cal w) (tcw_aggCost cal w) bitE lam
        - traceUtility (tcw_cumMI cal w) (tcw_cumCost cal w) bitE lam)
  <= utilityApproxBound (sc_epsMIAgg cal) (sc_epsCostAgg cal) bitE lam.
Proof.
  unfold traceUtility, utilityApproxBound.
  set (dMI := tcw_aggMI cal w - tcw_cumMI cal w).
  set (dCost := tcw_aggCost cal w - tcw_cumCost cal w).
  replace (tcw_aggMI cal w - lam * (tcw_aggCost cal w / bitE)
           - (tcw_cumMI cal w - lam * (tcw_cumCost cal w / bitE)))
     with (dMI + (- (lam * (dCost / bitE)))) by (unfold dMI, dCost; field; lra).
  eapply Rle_trans; [apply Rabs_triang |].
  rewrite Rabs_Ropp, Rabs_mult.
  unfold Rdiv.
  rewrite Rabs_mult.
  rewrite (Rabs_pos_eq (/ bitE)) by (left; apply Rinv_0_lt_compat; exact hbitE).
  pose proof (tcw_hMI cal w) as hMI.
  pose proof (tcw_hCost cal w) as hCost.
  assert (Hinv : 0 <= / bitE) by (left; apply Rinv_0_lt_compat; exact hbitE).
  assert (Hlam : 0 <= Rabs lam) by apply Rabs_pos.
  assert (Hmul1 : Rabs lam * Rabs dCost <= Rabs lam * sc_epsCostAgg cal)
    by (apply Rmult_le_compat_l; assumption).
  assert (Hmul2 : Rabs lam * Rabs dCost * / bitE <= Rabs lam * sc_epsCostAgg cal * / bitE)
    by (apply Rmult_le_compat_r; assumption).
  replace (Rabs lam * (Rabs dCost * / bitE)) with (Rabs lam * Rabs dCost * / bitE) by ring.
  unfold dMI, dCost in *. lra.
Qed.

Theorem traceCalibrationWitnessAt_bound_nonneg
    (cal : SolverCalibration) (w : TraceCalibrationWitnessAt cal)
    (bitE lam : R) (hbitE : 0 < bitE) :
  0 <= utilityApproxBound (sc_epsMIAgg cal) (sc_epsCostAgg cal) bitE lam.
Proof.
  unfold utilityApproxBound.
  pose proof (sc_epsMI_nn cal).
  pose proof (sc_epsCost_nn cal).
  assert (Hnum : 0 <= Rabs lam * sc_epsCostAgg cal)
    by (apply Rmult_le_pos; [apply Rabs_pos | assumption]).
  assert (Hdiv : 0 <= Rabs lam * sc_epsCostAgg cal / bitE).
  { unfold Rdiv. apply Rmult_le_pos; [exact Hnum | left; apply Rinv_0_lt_compat; exact hbitE]. }
  lra.
Qed.

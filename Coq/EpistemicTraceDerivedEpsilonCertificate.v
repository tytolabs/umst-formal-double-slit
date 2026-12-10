(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)

(* ================================================================== *)
(*  UMST-Formal-Double-Slit: EpistemicTraceDerivedEpsilonCertificate.v *)
(*                                                                     *)
(*  Constructive Coq twin of                                           *)
(*  Lean/EpistemicTraceDerivedEpsilonCertificate.lean (all 5 theorems).*)
(* ================================================================== *)

From Stdlib Require Import Reals Lra RIneq.

Open Scope R_scope.

Record NumericTraceRecord := mkNumericTraceRecord {
  ntr_aggMI   : R;
  ntr_aggCost : R;
}.

Record RolloutAggregate := mkRolloutAggregate {
  ra_cumMI   : R;
  ra_cumCost : R;
}.

Definition traceResidualMI (tau : NumericTraceRecord) (r : RolloutAggregate) : R :=
  Rabs (ntr_aggMI tau - ra_cumMI r).

Definition traceResidualCost (tau : NumericTraceRecord) (r : RolloutAggregate) : R :=
  Rabs (ntr_aggCost tau - ra_cumCost r).

Definition NumericTraceApproxConsistent
    (epsMI epsCost : R) (tau : NumericTraceRecord) (r : RolloutAggregate) : Prop :=
  0 <= epsMI /\ 0 <= epsCost /\
  Rabs (ntr_aggMI tau - ra_cumMI r) <= epsMI /\
  Rabs (ntr_aggCost tau - ra_cumCost r) <= epsCost.

Definition traceRecordPolicyUtility (tau : NumericTraceRecord) (bitE lam : R) : R :=
  ntr_aggMI tau - lam * (ntr_aggCost tau / bitE).

Definition policyUtility (r : RolloutAggregate) (bitE lam : R) : R :=
  ra_cumMI r - lam * (ra_cumCost r / bitE).

Definition utilityApproxBound (epsMI epsCost bitE lam : R) : R :=
  epsMI + Rabs lam * epsCost / bitE.

Record TraceEpsilonCertificate := mkTraceEpsilonCertificate {
  tec_trace   : NumericTraceRecord;
  tec_rollout : RolloutAggregate;
}.

Theorem traceResidualMI_nonneg (tau : NumericTraceRecord) (r : RolloutAggregate) :
  0 <= traceResidualMI tau r.
Proof.
  unfold traceResidualMI. apply Rabs_pos.
Qed.

Theorem traceResidualCost_nonneg (tau : NumericTraceRecord) (r : RolloutAggregate) :
  0 <= traceResidualCost tau r.
Proof.
  unfold traceResidualCost. apply Rabs_pos.
Qed.

Theorem traceResidual_numericApproxConsistent
    (tau : NumericTraceRecord) (r : RolloutAggregate) :
  NumericTraceApproxConsistent (traceResidualMI tau r) (traceResidualCost tau r) tau r.
Proof.
  unfold NumericTraceApproxConsistent, traceResidualMI, traceResidualCost.
  repeat split; try apply Rabs_pos; lra.
Qed.

Lemma utilityApproxBound_nonneg
    (epsMI epsCost bitE lam : R)
    (hbitE : 0 < bitE) (hMI : 0 <= epsMI) (hCost : 0 <= epsCost) :
  0 <= utilityApproxBound epsMI epsCost bitE lam.
Proof.
  unfold utilityApproxBound.
  assert (Hnum : 0 <= Rabs lam * epsCost) by (apply Rmult_le_pos; [apply Rabs_pos | exact hCost]).
  assert (Hdiv : 0 <= Rabs lam * epsCost / bitE).
  { unfold Rdiv. apply Rmult_le_pos; [exact Hnum | left; apply Rinv_0_lt_compat; exact hbitE]. }
  lra.
Qed.

Theorem traceEpsilonCertificate_utility_diff_le
    (c : TraceEpsilonCertificate) (bitE lam : R) (hbitE : 0 < bitE) :
  Rabs (traceRecordPolicyUtility (tec_trace c) bitE lam
        - policyUtility (tec_rollout c) bitE lam)
  <= utilityApproxBound
       (traceResidualMI (tec_trace c) (tec_rollout c))
       (traceResidualCost (tec_trace c) (tec_rollout c))
       bitE lam.
Proof.
  unfold traceRecordPolicyUtility, policyUtility, utilityApproxBound,
         traceResidualMI, traceResidualCost.
  set (dMI := ntr_aggMI (tec_trace c) - ra_cumMI (tec_rollout c)).
  set (dCost := ntr_aggCost (tec_trace c) - ra_cumCost (tec_rollout c)).
  replace (ntr_aggMI (tec_trace c) - lam * (ntr_aggCost (tec_trace c) / bitE)
           - (ra_cumMI (tec_rollout c) - lam * (ra_cumCost (tec_rollout c) / bitE)))
     with (dMI + (- (lam * (dCost / bitE)))) by (unfold dMI, dCost; field; lra).
  eapply Rle_trans; [apply Rabs_triang |].
  rewrite Rabs_Ropp, Rabs_mult.
  unfold Rdiv.
  rewrite Rabs_mult.
  rewrite (Rabs_pos_eq (/ bitE)) by (left; apply Rinv_0_lt_compat; exact hbitE).
  replace (Rabs lam * (Rabs dCost * / bitE)) with (Rabs lam * Rabs dCost * / bitE) by ring.
  lra.
Qed.

Theorem traceEpsilonCertificate_bound_nonneg
    (c : TraceEpsilonCertificate) (bitE lam : R) (hbitE : 0 < bitE) :
  0 <= utilityApproxBound
         (traceResidualMI (tec_trace c) (tec_rollout c))
         (traceResidualCost (tec_trace c) (tec_rollout c))
         bitE lam.
Proof.
  apply utilityApproxBound_nonneg;
    [exact hbitE | apply traceResidualMI_nonneg | apply traceResidualCost_nonneg].
Qed.

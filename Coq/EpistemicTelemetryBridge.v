(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)

(* ================================================================== *)
(*  UMST-Formal-Double-Slit: EpistemicTelemetryBridge.v                *)
(*                                                                     *)
(*  Self-contained constructive Coq twin of                            *)
(*  Lean/EpistemicTelemetryBridge.lean (3 predicates + 11 theorems).   *)
(* ================================================================== *)

From Stdlib Require Import Reals Lra RIneq Rpower PeanoNat Lia.

Open Scope R_scope.

Record RuntimeTelemetryAggregate := mkRuntimeTelemetryAggregate {
  rta_trajMI     : R;
  rta_effortCost : R;
}.

Record RuntimeTelemetryStep := mkRuntimeTelemetryStep {
  rts_trajMI     : R;
  rts_effortCost : R;
}.

Record RuntimeTelemetrySchema := mkRuntimeTelemetrySchema {
  rt_step : nat -> RuntimeTelemetryStep;
}.

Record PerStepNumericRecord := mkPerStepNumericRecord {
  ps_stepMI   : nat -> R;
  ps_stepCost : nat -> R;
}.

Record NumericTraceRecord := mkNumericTraceRecord {
  nt_aggMI   : R;
  nt_aggCost : R;
}.

Record EmittedStep := mkEmittedStep {
  es_stepMI     : R;
  es_stepCost   : R;
  es_admissible : bool;
  es_confidence : R;
}.

Record EmittedTraceSchema := mkEmittedTraceSchema {
  em_step : nat -> EmittedStep;
}.

Fixpoint sumN (f : nat -> R) (n : nat) : R :=
  match n with
  | O => 0
  | S k => sumN f k + f k
  end.

Lemma sumN_ext : forall (f g : nat -> R) (n : nat),
  (forall k, (k < n)%nat -> f k = g k) -> sumN f n = sumN g n.
Proof.
  intros f g n H. induction n as [| n IH]; simpl; [reflexivity |].
  rewrite IH by (intros k hk; apply H; lia).
  rewrite H by lia. reflexivity.
Qed.

Record RolloutModel := mkRolloutModel {
  rm_mi       : nat -> R;
  rm_cost     : nat -> R;
  rm_bitE     : R;
  rm_mi_nn    : forall k, 0 <= rm_mi k;
  rm_mi_le    : forall k, rm_mi k <= ln 2;
  rm_cost_nn  : forall k, 0 <= rm_cost k;
  rm_cost_le  : forall k, rm_cost k <= rm_bitE;
}.

Definition cumMI (R0 : RolloutModel) (n : nat) : R := sumN (rm_mi R0) n.
Definition cumCost (R0 : RolloutModel) (n : nat) : R := sumN (rm_cost R0) n.

Definition toNumericTraceRecordAgg (tau : RuntimeTelemetryAggregate) : NumericTraceRecord :=
  mkNumericTraceRecord (rta_trajMI tau) (rta_effortCost tau).

Definition toPerStepNumericRecord (tau : RuntimeTelemetrySchema) : PerStepNumericRecord :=
  mkPerStepNumericRecord
    (fun k => rts_trajMI (rt_step tau k))
    (fun k => rts_effortCost (rt_step tau k)).

Definition perStepToNumericTraceRecord (p : PerStepNumericRecord) (n : nat) : NumericTraceRecord :=
  mkNumericTraceRecord (sumN (ps_stepMI p) n) (sumN (ps_stepCost p) n).

Definition toEmittedTraceSchema (tau : RuntimeTelemetrySchema) : EmittedTraceSchema :=
  mkEmittedTraceSchema (fun k =>
    mkEmittedStep (rts_trajMI (rt_step tau k)) (rts_effortCost (rt_step tau k)) true 1).

Definition RuntimeTelemetryAggregateConsistent
    (tau : RuntimeTelemetryAggregate) (R0 : RolloutModel) (n : nat) : Prop :=
  rta_trajMI tau = cumMI R0 n /\ rta_effortCost tau = cumCost R0 n.

Definition RuntimeTelemetrySchemaConsistent
    (tau : RuntimeTelemetrySchema) (R0 : RolloutModel) (n : nat) : Prop :=
  forall k, (k < n)%nat ->
    rts_trajMI (rt_step tau k) = rm_mi R0 k /\
    rts_effortCost (rt_step tau k) = rm_cost R0 k.

Definition RuntimeTelemetrySchemaWellFormed
    (tau : RuntimeTelemetrySchema) (R0 : RolloutModel) (n : nat) : Prop :=
  forall k, (k < n)%nat ->
    0 <= rts_trajMI (rt_step tau k) /\
    rts_trajMI (rt_step tau k) <= ln 2 /\
    0 <= rts_effortCost (rt_step tau k) /\
    rts_effortCost (rt_step tau k) <= rm_bitE R0.

Definition PerStepNumericConsistent
    (p : PerStepNumericRecord) (R0 : RolloutModel) (n : nat) : Prop :=
  (forall k, (k < n)%nat -> ps_stepMI p k = rm_mi R0 k) /\
  (forall k, (k < n)%nat -> ps_stepCost p k = rm_cost R0 k).

Definition PerStepAggregateConsistent
    (p : PerStepNumericRecord) (R0 : RolloutModel) (n : nat) : Prop :=
  sumN (ps_stepMI p) n = cumMI R0 n /\ sumN (ps_stepCost p) n = cumCost R0 n.

Definition NumericTraceConsistent
    (nt : NumericTraceRecord) (R0 : RolloutModel) (n : nat) : Prop :=
  nt_aggMI nt = cumMI R0 n /\ nt_aggCost nt = cumCost R0 n.

Definition EmittedTraceRolloutConsistent
    (em : EmittedTraceSchema) (R0 : RolloutModel) (n : nat) : Prop :=
  forall k, (k < n)%nat ->
    es_stepMI (em_step em k) = rm_mi R0 k /\
    es_stepCost (em_step em k) = rm_cost R0 k.

Definition traceRecordPolicyUtility (nt : NumericTraceRecord) (bitE lam : R) : R :=
  nt_aggMI nt - lam * (nt_aggCost nt / bitE).

Definition policyUtility (R0 : RolloutModel) (n : nat) (bitE lam : R) : R :=
  cumMI R0 n - lam * (cumCost R0 n / bitE).

Definition ofRolloutSchema (R0 : RolloutModel) : RuntimeTelemetrySchema :=
  mkRuntimeTelemetrySchema (fun k => mkRuntimeTelemetryStep (rm_mi R0 k) (rm_cost R0 k)).

Definition ofRolloutAggregate (R0 : RolloutModel) (n : nat) : RuntimeTelemetryAggregate :=
  mkRuntimeTelemetryAggregate (cumMI R0 n) (cumCost R0 n).

Theorem telemetrySchemaConsistent_toPerStepConsistent
    (tau : RuntimeTelemetrySchema) (R0 : RolloutModel) (n : nat)
    (h : RuntimeTelemetrySchemaConsistent tau R0 n) :
  PerStepNumericConsistent (toPerStepNumericRecord tau) R0 n.
Proof.
  split; intros k hk; simpl; [exact (proj1 (h k hk)) | exact (proj2 (h k hk))].
Qed.

Theorem telemetrySchemaConsistent_toAggregateConsistent
    (tau : RuntimeTelemetrySchema) (R0 : RolloutModel) (n : nat)
    (h : RuntimeTelemetrySchemaConsistent tau R0 n) :
  PerStepAggregateConsistent (toPerStepNumericRecord tau) R0 n.
Proof.
  destruct (telemetrySchemaConsistent_toPerStepConsistent tau R0 n h) as [hMI hCost].
  split; apply sumN_ext; assumption.
Qed.

Theorem telemetrySchemaConsistent_toNumericTraceConsistent
    (tau : RuntimeTelemetrySchema) (R0 : RolloutModel) (n : nat)
    (h : RuntimeTelemetrySchemaConsistent tau R0 n) :
  NumericTraceConsistent (perStepToNumericTraceRecord (toPerStepNumericRecord tau) n) R0 n.
Proof.
  exact (telemetrySchemaConsistent_toAggregateConsistent tau R0 n h).
Qed.

Theorem telemetrySchemaConsistent_toEmittedRolloutConsistent
    (tau : RuntimeTelemetrySchema) (R0 : RolloutModel) (n : nat)
    (h : RuntimeTelemetrySchemaConsistent tau R0 n) :
  EmittedTraceRolloutConsistent (toEmittedTraceSchema tau) R0 n.
Proof.
  intros k hk. simpl. exact (h k hk).
Qed.

Theorem telemetryAggregateConsistent_toNumericTraceConsistent
    (tau : RuntimeTelemetryAggregate) (R0 : RolloutModel) (n : nat)
    (h : RuntimeTelemetryAggregateConsistent tau R0 n) :
  NumericTraceConsistent (toNumericTraceRecordAgg tau) R0 n.
Proof. exact h. Qed.

Theorem telemetrySchemaConsistent_policyUtility_eq
    (tau : RuntimeTelemetrySchema) (R0 : RolloutModel) (n : nat) (bitE lam : R)
    (h : RuntimeTelemetrySchemaConsistent tau R0 n) :
  traceRecordPolicyUtility (perStepToNumericTraceRecord (toPerStepNumericRecord tau) n) bitE lam
  = policyUtility R0 n bitE lam.
Proof.
  destruct (telemetrySchemaConsistent_toNumericTraceConsistent tau R0 n h) as [hMI hCost].
  unfold traceRecordPolicyUtility, policyUtility. rewrite hMI, hCost. reflexivity.
Qed.

Theorem telemetryAggregateConsistent_policyUtility_eq
    (tau : RuntimeTelemetryAggregate) (R0 : RolloutModel) (n : nat) (bitE lam : R)
    (h : RuntimeTelemetryAggregateConsistent tau R0 n) :
  traceRecordPolicyUtility (toNumericTraceRecordAgg tau) bitE lam
  = policyUtility R0 n bitE lam.
Proof.
  destruct h as [hMI hCost].
  unfold traceRecordPolicyUtility, policyUtility. simpl. rewrite hMI, hCost. reflexivity.
Qed.

Theorem ofRollout_schemaConsistent (R0 : RolloutModel) (n : nat) :
  RuntimeTelemetrySchemaConsistent (ofRolloutSchema R0) R0 n.
Proof. intros k _. split; reflexivity. Qed.

Theorem ofRollout_aggregateConsistent (R0 : RolloutModel) (n : nat) :
  RuntimeTelemetryAggregateConsistent (ofRolloutAggregate R0 n) R0 n.
Proof. split; reflexivity. Qed.

Theorem telemetrySchemaConsistent_wellFormed
    (tau : RuntimeTelemetrySchema) (R0 : RolloutModel) (n : nat)
    (h : RuntimeTelemetrySchemaConsistent tau R0 n) :
  RuntimeTelemetrySchemaWellFormed tau R0 n.
Proof.
  intros k hk. destruct (h k hk) as [hMI hCost].
  rewrite hMI, hCost.
  repeat split; [apply rm_mi_nn | apply rm_mi_le | apply rm_cost_nn | apply rm_cost_le].
Qed.

Theorem ofRollout_schemaWellFormed (R0 : RolloutModel) (n : nat) :
  RuntimeTelemetrySchemaWellFormed (ofRolloutSchema R0) R0 n.
Proof.
  apply telemetrySchemaConsistent_wellFormed.
  apply ofRollout_schemaConsistent.
Qed.

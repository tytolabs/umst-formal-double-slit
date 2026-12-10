(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)
(**
  UMST-Formal-Double-Slit — EpistemicRuntimeSchemaContract (Coq twin).

  Mirrors `Lean/EpistemicRuntimeSchemaContract.lean`:
  formalizes the minimal runtime-emitted step schema and proves that when
  emitted `stepMI` and `stepCost` fields agree with the abstract rollout on
  the first `n` steps, per-step, aggregate, numeric-trace, and policy-utility
  contracts all hold, and `ofRollout` satisfies well-formedness and all
  consistency contracts. Complete constructive proofs.
*)

From Stdlib Require Import ZArith Lia.
Open Scope Z_scope.

Fixpoint sum_first (f : nat -> Z) (n : nat) : Z :=
  match n with
  | O => 0
  | S m => sum_first f m + f m
  end.

Lemma sum_first_ext : forall (f g : nat -> Z) (n : nat),
  (forall k, (k < n)%nat -> f k = g k) ->
  sum_first f n = sum_first g n.
Proof.
  intros f g n. induction n as [| m IH]; intros Hext.
  - reflexivity.
  - simpl. rewrite IH.
    + rewrite Hext by lia. reflexivity.
    + intros k Hk. apply Hext. lia.
Qed.

Record EmittedStepRecord : Type := mkEmittedStep {
  es_stepMI : Z;
  es_stepCost : Z;
  es_thermodynamicAdmissible : bool;
  es_confidence : Z
}.

Record EmittedTraceSchema : Type := mkEmittedTrace {
  et_step : nat -> EmittedStepRecord
}.

Record PerStepNumericRecord : Type := mkPerStepNumeric {
  ps_stepMI : nat -> Z;
  ps_stepCost : nat -> Z
}.

Record NumericTraceRecord : Type := mkNumericTrace {
  nt_aggMI : Z;
  nt_aggCost : Z
}.

Record RolloutSpec : Type := mkRolloutSpec {
  rs_ln2Bound : Z;
  rs_bitEnergy : Z;
  rs_stepMI : nat -> Z;
  rs_stepCost : nat -> Z;
  rs_stepMI_nonneg : forall k, 0 <= rs_stepMI k;
  rs_stepMI_le_ln2 : forall k, rs_stepMI k <= rs_ln2Bound;
  rs_stepCost_nonneg : forall k, 0 <= rs_stepCost k;
  rs_stepCost_le_bit : forall k, rs_stepCost k <= rs_bitEnergy
}.

Definition toPerStepNumericRecord (tau : EmittedTraceSchema) : PerStepNumericRecord :=
  mkPerStepNumeric (fun k => es_stepMI (et_step tau k))
                   (fun k => es_stepCost (et_step tau k)).

Definition toNumericTraceRecord (n : nat) (r : PerStepNumericRecord) : NumericTraceRecord :=
  mkNumericTrace (sum_first (ps_stepMI r) n)
                 (sum_first (ps_stepCost r) n).

Definition ofRollout (rs : RolloutSpec) : EmittedTraceSchema :=
  mkEmittedTrace (fun k => mkEmittedStep (rs_stepMI rs k) (rs_stepCost rs k) true 1).

Definition EmittedTraceWellFormed (n : nat) (rs : RolloutSpec) (tau : EmittedTraceSchema) : Prop :=
  forall k, (k < n)%nat ->
    0 <= es_stepMI (et_step tau k) /\
    es_stepMI (et_step tau k) <= rs_ln2Bound rs /\
    0 <= es_stepCost (et_step tau k) /\
    es_stepCost (et_step tau k) <= rs_bitEnergy rs /\
    0 <= es_confidence (et_step tau k) /\
    es_confidence (et_step tau k) <= 1.

Definition EmittedTraceRolloutConsistent (n : nat) (rs : RolloutSpec) (tau : EmittedTraceSchema) : Prop :=
  forall k, (k < n)%nat ->
    es_stepMI (et_step tau k) = rs_stepMI rs k /\
    es_stepCost (et_step tau k) = rs_stepCost rs k.

Definition PerStepNumericConsistent (n : nat) (rs : RolloutSpec) (r : PerStepNumericRecord) : Prop :=
  (forall k, (k < n)%nat -> ps_stepMI r k = rs_stepMI rs k) /\
  (forall k, (k < n)%nat -> ps_stepCost r k = rs_stepCost rs k).

Definition PerStepAggregateConsistent (n : nat) (rs : RolloutSpec) (r : PerStepNumericRecord) : Prop :=
  sum_first (ps_stepMI r) n = sum_first (rs_stepMI rs) n /\
  sum_first (ps_stepCost r) n = sum_first (rs_stepCost rs) n.

Definition NumericTraceConsistent (n : nat) (rs : RolloutSpec) (tr : NumericTraceRecord) : Prop :=
  nt_aggMI tr = sum_first (rs_stepMI rs) n /\
  nt_aggCost tr = sum_first (rs_stepCost rs) n.

Definition traceRecordPolicyUtility (tr : NumericTraceRecord) (lam : Z) : Z :=
  nt_aggMI tr - lam * nt_aggCost tr.

Definition policyUtility (rs : RolloutSpec) (n : nat) (lam : Z) : Z :=
  sum_first (rs_stepMI rs) n - lam * sum_first (rs_stepCost rs) n.

Theorem emittedRolloutConsistent_toPerStepConsistent :
  forall (n : nat) (rs : RolloutSpec) (tau : EmittedTraceSchema),
    EmittedTraceRolloutConsistent n rs tau ->
    PerStepNumericConsistent n rs (toPerStepNumericRecord tau).
Proof.
  intros n rs tau H. split; intros k Hk; simpl.
  - exact (proj1 (H k Hk)).
  - exact (proj2 (H k Hk)).
Qed.

Theorem emittedRolloutConsistent_toAggregateConsistent :
  forall (n : nat) (rs : RolloutSpec) (tau : EmittedTraceSchema),
    EmittedTraceRolloutConsistent n rs tau ->
    PerStepAggregateConsistent n rs (toPerStepNumericRecord tau).
Proof.
  intros n rs tau H.
  destruct (emittedRolloutConsistent_toPerStepConsistent n rs tau H) as [Hmi Hcost].
  split; apply sum_first_ext; assumption.
Qed.

Theorem emittedRolloutConsistent_toNumericTraceConsistent :
  forall (n : nat) (rs : RolloutSpec) (tau : EmittedTraceSchema),
    EmittedTraceRolloutConsistent n rs tau ->
    NumericTraceConsistent n rs (toNumericTraceRecord n (toPerStepNumericRecord tau)).
Proof.
  intros n rs tau H.
  exact (emittedRolloutConsistent_toAggregateConsistent n rs tau H).
Qed.

Theorem emittedRolloutConsistent_policyUtility_eq :
  forall (n : nat) (rs : RolloutSpec) (tau : EmittedTraceSchema) (lam : Z),
    EmittedTraceRolloutConsistent n rs tau ->
    traceRecordPolicyUtility (toNumericTraceRecord n (toPerStepNumericRecord tau)) lam =
    policyUtility rs n lam.
Proof.
  intros n rs tau lam H.
  destruct (emittedRolloutConsistent_toNumericTraceConsistent n rs tau H) as [Hmi Hcost].
  unfold traceRecordPolicyUtility, policyUtility.
  rewrite Hmi, Hcost. reflexivity.
Qed.

Theorem ofRollout_rolloutConsistent :
  forall (n : nat) (rs : RolloutSpec),
    EmittedTraceRolloutConsistent n rs (ofRollout rs).
Proof.
  intros n rs k Hk. split; reflexivity.
Qed.

Theorem ofRollout_wellFormed :
  forall (n : nat) (rs : RolloutSpec),
    EmittedTraceWellFormed n rs (ofRollout rs).
Proof.
  intros n rs k Hk. simpl.
  repeat split.
  - apply rs_stepMI_nonneg.
  - apply rs_stepMI_le_ln2.
  - apply rs_stepCost_nonneg.
  - apply rs_stepCost_le_bit.
  - lia.
  - lia.
Qed.

Theorem ofRollout_numericTraceConsistent :
  forall (n : nat) (rs : RolloutSpec),
    NumericTraceConsistent n rs (toNumericTraceRecord n (toPerStepNumericRecord (ofRollout rs))).
Proof.
  intros n rs.
  apply emittedRolloutConsistent_toNumericTraceConsistent.
  apply ofRollout_rolloutConsistent.
Qed.

Theorem ofRollout_policyUtility_eq :
  forall (n : nat) (rs : RolloutSpec) (lam : Z),
    traceRecordPolicyUtility (toNumericTraceRecord n (toPerStepNumericRecord (ofRollout rs))) lam =
    policyUtility rs n lam.
Proof.
  intros n rs lam.
  apply emittedRolloutConsistent_policyUtility_eq.
  apply ofRollout_rolloutConsistent.
Qed.

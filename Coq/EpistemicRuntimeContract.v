(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)

(* ================================================================== *)
(*  UMST-Formal-Double-Slit: EpistemicRuntimeContract.v                *)
(*                                                                     *)
(*  Self-contained constructive Coq twin of                            *)
(*  Lean/EpistemicRuntimeContract.lean (3 predicates + 9 theorems).    *)
(* ================================================================== *)

From Stdlib Require Import Reals Lra RIneq Rpower PeanoNat Lia.

Open Scope R_scope.

Record RuntimePolicyModel (State Probe : Type) := mkRPM {
  rpm_step      : Probe -> State -> State;
  rpm_mi        : Probe -> State -> R;
  rpm_cost      : Probe -> State -> R;
  rpm_bitE      : R;
  rpm_admissible : Probe -> State -> Prop;
  rpm_mi_le     : forall p s, rpm_mi p s <= ln 2;
  rpm_cost_le   : forall p s, rpm_cost p s <= rpm_bitE;
}.

Arguments rpm_step {State Probe} _ _ _.
Arguments rpm_mi {State Probe} _ _ _.
Arguments rpm_cost {State Probe} _ _ _.
Arguments rpm_bitE {State Probe} _.
Arguments rpm_admissible {State Probe} _ _ _.
Arguments rpm_mi_le {State Probe} _ _ _.
Arguments rpm_cost_le {State Probe} _ _ _.

Fixpoint rollout {State Probe : Type} (M : RuntimePolicyModel State Probe)
    (pi : nat -> Probe) (k : nat) (s0 : State) : State :=
  match k with
  | O => s0
  | S j => rpm_step M (pi j) (rollout M pi j s0)
  end.

Definition traceStateAt {State Probe : Type} (M : RuntimePolicyModel State Probe)
    (pi : nat -> Probe) (s0 : State) (k : nat) : State :=
  rollout M pi k s0.

Fixpoint sumN (f : nat -> R) (n : nat) : R :=
  match n with
  | O => 0
  | S k => sumN f k + f k
  end.

Definition cumulativeEpistemicMI {State Probe : Type} (M : RuntimePolicyModel State Probe)
    (pi : nat -> Probe) (n : nat) (s0 : State) : R :=
  sumN (fun k => rpm_mi M (pi k) (traceStateAt M pi s0 k)) n.

Definition cumulativeEpistemicLandauerCost {State Probe : Type} (M : RuntimePolicyModel State Probe)
    (pi : nat -> Probe) (n : nat) (s0 : State) : R :=
  sumN (fun k => rpm_cost M (pi k) (traceStateAt M pi s0 k)) n.

(* Predicate 1: RuntimeTraceCoherent *)
Definition RuntimeTraceCoherent {State Probe : Type} (M : RuntimePolicyModel State Probe)
    (pi : nat -> Probe) (n : nat) (s0 : State) : Prop :=
  traceStateAt M pi s0 0 = s0 /\
  forall k, (k < n)%nat ->
    traceStateAt M pi s0 (S k) = rpm_step M (pi k) (traceStateAt M pi s0 k).

(* Predicate 2: RuntimeTraceContractMI *)
Definition RuntimeTraceContractMI {State Probe : Type} (M : RuntimePolicyModel State Probe)
    (pi : nat -> Probe) (n : nat) (s0 : State) : Prop :=
  cumulativeEpistemicMI M pi n s0 =
    sumN (fun k => rpm_mi M (pi k) (traceStateAt M pi s0 k)) n.

(* Predicate 3: RuntimeTraceContractLandauer *)
Definition RuntimeTraceContractLandauer {State Probe : Type} (M : RuntimePolicyModel State Probe)
    (pi : nat -> Probe) (n : nat) (s0 : State) : Prop :=
  cumulativeEpistemicLandauerCost M pi n s0 =
    sumN (fun k => rpm_cost M (pi k) (traceStateAt M pi s0 k)) n.

Definition PolicyAdmissible {State Probe : Type} (M : RuntimePolicyModel State Probe)
    (pi : nat -> Probe) (n : nat) (s0 : State) : Prop :=
  forall k, (k < n)%nat -> rpm_admissible M (pi k) (traceStateAt M pi s0 k).

Definition policyUtility {State Probe : Type} (M : RuntimePolicyModel State Probe)
    (pi : nat -> Probe) (n : nat) (s0 : State) (bitE lam : R) : R :=
  cumulativeEpistemicMI M pi n s0 - lam * (cumulativeEpistemicLandauerCost M pi n s0 / bitE).

Definition IsConstrainedOptimalPolicyAt {State Probe I : Type} (M : RuntimePolicyModel State Probe)
    (family : I -> nat -> Probe) (n : nat) (s0 : State) (bitE lam : R) (i : I) : Prop :=
  PolicyAdmissible M (family i) n s0 /\
  forall j, PolicyAdmissible M (family j) n s0 ->
    policyUtility M (family j) n s0 bitE lam <= policyUtility M (family i) n s0 bitE lam.

(* 1. traceStateAt_zero *)
Theorem traceStateAt_zero {State Probe : Type} (M : RuntimePolicyModel State Probe)
    (pi : nat -> Probe) (s0 : State) :
  traceStateAt M pi s0 0 = s0.
Proof. reflexivity. Qed.

(* 2. traceStateAt_succ *)
Theorem traceStateAt_succ {State Probe : Type} (M : RuntimePolicyModel State Probe)
    (pi : nat -> Probe) (s0 : State) (k : nat) :
  traceStateAt M pi s0 (S k) = rpm_step M (pi k) (traceStateAt M pi s0 k).
Proof. reflexivity. Qed.

(* 3. rollout_satisfies_traceCoherent *)
Theorem rollout_satisfies_traceCoherent {State Probe : Type} (M : RuntimePolicyModel State Probe)
    (pi : nat -> Probe) (n : nat) (s0 : State) :
  RuntimeTraceCoherent M pi n s0.
Proof. split; [reflexivity | intros k _; reflexivity]. Qed.

(* 4. rollout_satisfies_traceContractMI *)
Theorem rollout_satisfies_traceContractMI {State Probe : Type} (M : RuntimePolicyModel State Probe)
    (pi : nat -> Probe) (n : nat) (s0 : State) :
  RuntimeTraceContractMI M pi n s0.
Proof. reflexivity. Qed.

(* 5. rollout_satisfies_traceContractLandauer *)
Theorem rollout_satisfies_traceContractLandauer {State Probe : Type} (M : RuntimePolicyModel State Probe)
    (pi : nat -> Probe) (n : nat) (s0 : State) :
  RuntimeTraceContractLandauer M pi n s0.
Proof. reflexivity. Qed.

(* 6. policyAdmissible_iff_traceStepsAdmissible *)
Theorem policyAdmissible_iff_traceStepsAdmissible {State Probe : Type} (M : RuntimePolicyModel State Probe)
    (pi : nat -> Probe) (n : nat) (s0 : State) :
  PolicyAdmissible M pi n s0 <->
    forall k, (k < n)%nat -> rpm_admissible M (pi k) (traceStateAt M pi s0 k).
Proof. split; exact (fun h => h). Qed.

(* 7. constrainedOptimal_traceUtilityDominates *)
Theorem constrainedOptimal_traceUtilityDominates {State Probe I : Type} (M : RuntimePolicyModel State Probe)
    (family : I -> nat -> Probe) (n : nat) (s0 : State) (bitE lam : R) (i j : I)
    (hopt : IsConstrainedOptimalPolicyAt M family n s0 bitE lam i)
    (hadm : PolicyAdmissible M (family j) n s0) :
  policyUtility M (family j) n s0 bitE lam <= policyUtility M (family i) n s0 bitE lam.
Proof. exact (proj2 hopt j hadm). Qed.

(* 8. traceStep_MI_le_log_two *)
Theorem traceStep_MI_le_log_two {State Probe : Type} (M : RuntimePolicyModel State Probe)
    (pi : nat -> Probe) (n : nat) (s0 : State) (k : nat) (_hk : (k < n)%nat) :
  rpm_mi M (pi k) (traceStateAt M pi s0 k) <= ln 2.
Proof. exact (rpm_mi_le M (pi k) (traceStateAt M pi s0 k)). Qed.

(* 9. traceStep_landauer_le_bitEnergy *)
Theorem traceStep_landauer_le_bitEnergy {State Probe : Type} (M : RuntimePolicyModel State Probe)
    (pi : nat -> Probe) (n : nat) (s0 : State) (k : nat) (_hk : (k < n)%nat) :
  rpm_cost M (pi k) (traceStateAt M pi s0 k) <= rpm_bitE M.
Proof. exact (rpm_cost_le M (pi k) (traceStateAt M pi s0 k)). Qed.

-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
-- UMST-Formal-Double-Slit — EpistemicTraceDerivedEpsilonCertificate (Agda --safe twin, all 5 theorems).

{-# OPTIONS --safe #-}

module EpistemicTraceDerivedEpsilonCertificate where

open import Agda.Builtin.Equality using (_≡_; refl)

record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

record CertModel : Set₁ where
  field
    Val     : Set
    zeroV   : Val
    _⊕_     : Val → Val → Val
    _⊖_     : Val → Val → Val
    _⊗_     : Val → Val → Val
    _⊘_     : Val → Val → Val
    absV    : Val → Val
    _≤V_    : Val → Val → Set
    abs-nn  : ∀ x → zeroV ≤V absV x
    ≤V-refl : ∀ x → x ≤V x
    add-nn  : ∀ {a b} → zeroV ≤V a → zeroV ≤V b → zeroV ≤V (a ⊕ b)
    mul-nn  : ∀ {a b} → zeroV ≤V a → zeroV ≤V b → zeroV ≤V (a ⊗ b)
    div-nn  : ∀ {a b} → zeroV ≤V a → zeroV ≤V b → zeroV ≤V (a ⊘ b)
    util-diff-le :
      ∀ (aggMI aggCost cumMI cumCost bitE lam : Val) →
      zeroV ≤V bitE →
      absV ((aggMI ⊖ (lam ⊗ (aggCost ⊘ bitE))) ⊖ (cumMI ⊖ (lam ⊗ (cumCost ⊘ bitE))))
        ≤V (absV (aggMI ⊖ cumMI) ⊕ ((absV lam ⊗ absV (aggCost ⊖ cumCost)) ⊘ bitE))

module Laws (M : CertModel) where
  open CertModel M

  record NumericTraceRecord : Set where
    constructor mkNTR
    field
      aggMI   : Val
      aggCost : Val

  record RolloutAggregate : Set where
    constructor mkRA
    field
      cumMI   : Val
      cumCost : Val

  record TraceEpsilonCertificate : Set where
    constructor mkCert
    field
      trace   : NumericTraceRecord
      rollout : RolloutAggregate

  traceResidualMI : NumericTraceRecord → RolloutAggregate → Val
  traceResidualMI τ r = absV (NumericTraceRecord.aggMI τ ⊖ RolloutAggregate.cumMI r)

  traceResidualCost : NumericTraceRecord → RolloutAggregate → Val
  traceResidualCost τ r = absV (NumericTraceRecord.aggCost τ ⊖ RolloutAggregate.cumCost r)

  NumericTraceApproxConsistent : Val → Val → NumericTraceRecord → RolloutAggregate → Set
  NumericTraceApproxConsistent eMI eCost τ r =
    (zeroV ≤V eMI) × ((zeroV ≤V eCost) × ((traceResidualMI τ r ≤V eMI) × (traceResidualCost τ r ≤V eCost)))

  traceRecordPolicyUtility : NumericTraceRecord → Val → Val → Val
  traceRecordPolicyUtility τ bitE lam =
    NumericTraceRecord.aggMI τ ⊖ (lam ⊗ (NumericTraceRecord.aggCost τ ⊘ bitE))

  policyUtility : RolloutAggregate → Val → Val → Val
  policyUtility r bitE lam =
    RolloutAggregate.cumMI r ⊖ (lam ⊗ (RolloutAggregate.cumCost r ⊘ bitE))

  utilityApproxBound : Val → Val → Val → Val → Val
  utilityApproxBound eMI eCost bitE lam = eMI ⊕ ((absV lam ⊗ eCost) ⊘ bitE)

  -- 1. traceResidualMI_nonneg
  traceResidualMI-nonneg : ∀ τ r → zeroV ≤V traceResidualMI τ r
  traceResidualMI-nonneg τ r = abs-nn (NumericTraceRecord.aggMI τ ⊖ RolloutAggregate.cumMI r)

  -- 2. traceResidualCost_nonneg
  traceResidualCost-nonneg : ∀ τ r → zeroV ≤V traceResidualCost τ r
  traceResidualCost-nonneg τ r = abs-nn (NumericTraceRecord.aggCost τ ⊖ RolloutAggregate.cumCost r)

  -- 3. traceResidual_numericApproxConsistent
  traceResidual-numericApproxConsistent :
    ∀ τ r → NumericTraceApproxConsistent (traceResidualMI τ r) (traceResidualCost τ r) τ r
  traceResidual-numericApproxConsistent τ r =
    traceResidualMI-nonneg τ r ,
    (traceResidualCost-nonneg τ r ,
    (≤V-refl (traceResidualMI τ r) , ≤V-refl (traceResidualCost τ r)))

  -- 4. traceEpsilonCertificate_utility_diff_le
  traceEpsilonCertificate-utility-diff-le :
    ∀ c bitE lam → zeroV ≤V bitE →
    absV (traceRecordPolicyUtility (TraceEpsilonCertificate.trace c) bitE lam
          ⊖ policyUtility (TraceEpsilonCertificate.rollout c) bitE lam)
      ≤V utilityApproxBound
           (traceResidualMI (TraceEpsilonCertificate.trace c) (TraceEpsilonCertificate.rollout c))
           (traceResidualCost (TraceEpsilonCertificate.trace c) (TraceEpsilonCertificate.rollout c))
           bitE lam
  traceEpsilonCertificate-utility-diff-le c bitE lam hbitE =
    util-diff-le
      (NumericTraceRecord.aggMI (TraceEpsilonCertificate.trace c))
      (NumericTraceRecord.aggCost (TraceEpsilonCertificate.trace c))
      (RolloutAggregate.cumMI (TraceEpsilonCertificate.rollout c))
      (RolloutAggregate.cumCost (TraceEpsilonCertificate.rollout c))
      bitE lam hbitE

  -- 5. traceEpsilonCertificate_bound_nonneg
  traceEpsilonCertificate-bound-nonneg :
    ∀ c bitE lam → zeroV ≤V bitE →
    zeroV ≤V utilityApproxBound
               (traceResidualMI (TraceEpsilonCertificate.trace c) (TraceEpsilonCertificate.rollout c))
               (traceResidualCost (TraceEpsilonCertificate.trace c) (TraceEpsilonCertificate.rollout c))
               bitE lam
  traceEpsilonCertificate-bound-nonneg c bitE lam hbitE =
    add-nn
      (traceResidualMI-nonneg (TraceEpsilonCertificate.trace c) (TraceEpsilonCertificate.rollout c))
      (div-nn
        (mul-nn (abs-nn lam)
          (traceResidualCost-nonneg (TraceEpsilonCertificate.trace c) (TraceEpsilonCertificate.rollout c)))
        hbitE)

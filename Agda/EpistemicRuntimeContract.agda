-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
-- UMST-Formal-Double-Slit — EpistemicRuntimeContract (Agda --safe twin, all 12 declarations).

{-# OPTIONS --safe #-}

module EpistemicRuntimeContract where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)

record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

record _↔_ (A B : Set) : Set where
  constructor mkIff
  field
    to   : A → B
    from : B → A

data _<_ : Nat → Nat → Set where
  z<s : ∀ {n} → zero < suc n
  s<s : ∀ {m n} → m < n → suc m < suc n

record RuntimePolicyModel : Set₁ where
  field
    State      : Set
    Probe      : Set
    Val        : Set
    zeroV      : Val
    ln2V       : Val
    bitEV      : Val
    _⊕_        : Val → Val → Val
    _⊖_        : Val → Val → Val
    _⊗_        : Val → Val → Val
    _⊘_        : Val → Val → Val
    _≤V_       : Val → Val → Set
    stepProbe  : Probe → State → State
    stepMI     : Probe → State → Val
    stepCost   : Probe → State → Val
    stepAdm    : Probe → State → Set
    miLeLn2    : ∀ p s → stepMI p s ≤V ln2V
    costLeBitE : ∀ p s → stepCost p s ≤V bitEV

module Laws (M : RuntimePolicyModel) where
  open RuntimePolicyModel M

  rollout : (Nat → Probe) → Nat → State → State
  rollout _ zero    s0 = s0
  rollout π (suc k) s0 = stepProbe (π k) (rollout π k s0)

  traceStateAt : (Nat → Probe) → State → Nat → State
  traceStateAt π s0 k = rollout π k s0

  sumN : (Nat → Val) → Nat → Val
  sumN _ zero    = zeroV
  sumN f (suc k) = sumN f k ⊕ f k

  cumulativeEpistemicMI : (Nat → Probe) → Nat → State → Val
  cumulativeEpistemicMI π n s0 = sumN (λ k → stepMI (π k) (traceStateAt π s0 k)) n

  cumulativeEpistemicLandauerCost : (Nat → Probe) → Nat → State → Val
  cumulativeEpistemicLandauerCost π n s0 = sumN (λ k → stepCost (π k) (traceStateAt π s0 k)) n

  -- Predicate 1: RuntimeTraceCoherent
  RuntimeTraceCoherent : (Nat → Probe) → Nat → State → Set
  RuntimeTraceCoherent π n s0 =
    (traceStateAt π s0 zero ≡ s0) ×
    (∀ k → k < n → traceStateAt π s0 (suc k) ≡ stepProbe (π k) (traceStateAt π s0 k))

  -- Predicate 2: RuntimeTraceContractMI
  RuntimeTraceContractMI : (Nat → Probe) → Nat → State → Set
  RuntimeTraceContractMI π n s0 =
    cumulativeEpistemicMI π n s0 ≡ sumN (λ k → stepMI (π k) (traceStateAt π s0 k)) n

  -- Predicate 3: RuntimeTraceContractLandauer
  RuntimeTraceContractLandauer : (Nat → Probe) → Nat → State → Set
  RuntimeTraceContractLandauer π n s0 =
    cumulativeEpistemicLandauerCost π n s0 ≡ sumN (λ k → stepCost (π k) (traceStateAt π s0 k)) n

  PolicyAdmissible : (Nat → Probe) → Nat → State → Set
  PolicyAdmissible π n s0 = ∀ k → k < n → stepAdm (π k) (traceStateAt π s0 k)

  policyUtility : (Nat → Probe) → Nat → State → Val → Val → Val
  policyUtility π n s0 bitE lam =
    cumulativeEpistemicMI π n s0 ⊖ (lam ⊗ (cumulativeEpistemicLandauerCost π n s0 ⊘ bitE))

  IsConstrainedOptimalPolicyAt :
    ∀ {I : Set} → (I → Nat → Probe) → Nat → State → Val → Val → I → Set
  IsConstrainedOptimalPolicyAt family n s0 bitE lam i =
    PolicyAdmissible (family i) n s0 ×
    (∀ j → PolicyAdmissible (family j) n s0 →
      policyUtility (family j) n s0 bitE lam ≤V policyUtility (family i) n s0 bitE lam)

  -- 1. traceStateAt_zero
  traceStateAt-zero : ∀ π s0 → traceStateAt π s0 zero ≡ s0
  traceStateAt-zero _ _ = refl

  -- 2. traceStateAt_succ
  traceStateAt-succ : ∀ π s0 k → traceStateAt π s0 (suc k) ≡ stepProbe (π k) (traceStateAt π s0 k)
  traceStateAt-succ _ _ _ = refl

  -- 3. rollout_satisfies_traceCoherent
  rollout-satisfies-traceCoherent : ∀ π n s0 → RuntimeTraceCoherent π n s0
  rollout-satisfies-traceCoherent _ _ _ = refl , (λ _ _ → refl)

  -- 4. rollout_satisfies_traceContractMI
  rollout-satisfies-traceContractMI : ∀ π n s0 → RuntimeTraceContractMI π n s0
  rollout-satisfies-traceContractMI _ _ _ = refl

  -- 5. rollout_satisfies_traceContractLandauer
  rollout-satisfies-traceContractLandauer : ∀ π n s0 → RuntimeTraceContractLandauer π n s0
  rollout-satisfies-traceContractLandauer _ _ _ = refl

  -- 6. policyAdmissible_iff_traceStepsAdmissible
  policyAdmissible-iff-traceStepsAdmissible :
    ∀ π n s0 → PolicyAdmissible π n s0 ↔ (∀ k → k < n → stepAdm (π k) (traceStateAt π s0 k))
  policyAdmissible-iff-traceStepsAdmissible _ _ _ = mkIff (λ h → h) (λ h → h)

  -- 7. constrainedOptimal_traceUtilityDominates
  constrainedOptimal-traceUtilityDominates :
    ∀ {I : Set} (family : I → Nat → Probe) n s0 bitE lam i →
    IsConstrainedOptimalPolicyAt family n s0 bitE lam i →
    ∀ j → PolicyAdmissible (family j) n s0 →
    policyUtility (family j) n s0 bitE lam ≤V policyUtility (family i) n s0 bitE lam
  constrainedOptimal-traceUtilityDominates _ _ _ _ _ _ hopt j hadm = _×_.snd hopt j hadm

  -- 8. traceStep_MI_le_log_two
  traceStep-MI-le-log-two : ∀ π n s0 k → k < n → stepMI (π k) (traceStateAt π s0 k) ≤V ln2V
  traceStep-MI-le-log-two π _ s0 k _ = miLeLn2 (π k) (traceStateAt π s0 k)

  -- 9. traceStep_landauer_le_bitEnergy
  traceStep-landauer-le-bitEnergy : ∀ π n s0 k → k < n → stepCost (π k) (traceStateAt π s0 k) ≤V bitEV
  traceStep-landauer-le-bitEnergy π _ s0 k _ = costLeBitE (π k) (traceStateAt π s0 k)

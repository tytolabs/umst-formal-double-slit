-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
-- UMST-Formal-Double-Slit — EpistemicTelemetryBridge (Agda --safe twin, all 14 declarations).

{-# OPTIONS --safe #-}

module EpistemicTelemetryBridge where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Equality using (_≡_; refl)

record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x₁ x₂ : A} {y₁ y₂ : B} →
        x₁ ≡ x₂ → y₁ ≡ y₂ → f x₁ y₁ ≡ f x₂ y₂
cong₂ f refl refl = refl

data _<_ : Nat → Nat → Set where
  z<s : ∀ {n} → zero < suc n
  s<s : ∀ {m n} → m < n → suc m < suc n

<-suc : ∀ {k m} → k < m → k < suc m
<-suc z<s     = z<s
<-suc (s<s p) = s<s (<-suc p)

<-step : ∀ m → m < suc m
<-step zero    = z<s
<-step (suc m) = s<s (<-step m)

record BridgeModel : Set₁ where
  field
    Val     : Set
    zeroV   : Val
    oneV    : Val
    ln2V    : Val
    _⊕_     : Val → Val → Val
    _⊖_     : Val → Val → Val
    _⊗_     : Val → Val → Val
    _⊘_     : Val → Val → Val
    _≤V_    : Val → Val → Set
    subst≤L : ∀ {a b c} → a ≡ b → a ≤V c → b ≤V c
    subst≤R : ∀ {a b c} → b ≡ c → a ≤V b → a ≤V c

module Laws (M : BridgeModel) where
  open BridgeModel M

  sumN : (Nat → Val) → Nat → Val
  sumN f zero    = zeroV
  sumN f (suc m) = sumN f m ⊕ f m

  sumN-ext : ∀ (f g : Nat → Val) n → (∀ k → k < n → f k ≡ g k) → sumN f n ≡ sumN g n
  sumN-ext f g zero    _ = refl
  sumN-ext f g (suc m) h =
    cong₂ _⊕_ (sumN-ext f g m (λ k hk → h k (<-suc hk))) (h m (<-step m))

  record RolloutModel : Set where
    constructor mkRM
    field
      rmMI     : Nat → Val
      rmCost   : Nat → Val
      rmBitE   : Val
      rmMINN   : ∀ k → zeroV ≤V rmMI k
      rmMILe   : ∀ k → rmMI k ≤V ln2V
      rmCostNN : ∀ k → zeroV ≤V rmCost k
      rmCostLe : ∀ k → rmCost k ≤V rmBitE

  cumMI : RolloutModel → Nat → Val
  cumMI R n = sumN (RolloutModel.rmMI R) n

  cumCost : RolloutModel → Nat → Val
  cumCost R n = sumN (RolloutModel.rmCost R) n

  record RuntimeTelemetryAggregate : Set where
    constructor mkRTA
    field
      rtaTrajMI     : Val
      rtaEffortCost : Val

  record RuntimeTelemetryStep : Set where
    constructor mkRTS
    field
      rtsTrajMI     : Val
      rtsEffortCost : Val

  record RuntimeTelemetrySchema : Set where
    constructor mkRT
    field
      rtStep : Nat → RuntimeTelemetryStep

  record PerStepNumericRecord : Set where
    constructor mkPS
    field
      psStepMI   : Nat → Val
      psStepCost : Nat → Val

  record NumericTraceRecord : Set where
    constructor mkNT
    field
      ntAggMI   : Val
      ntAggCost : Val

  record EmittedStep : Set where
    constructor mkES
    field
      esStepMI     : Val
      esStepCost   : Val
      esAdmissible : Bool
      esConfidence : Val

  record EmittedTraceSchema : Set where
    constructor mkEM
    field
      emStep : Nat → EmittedStep

  toNumericTraceRecordAgg : RuntimeTelemetryAggregate → NumericTraceRecord
  toNumericTraceRecordAgg τ =
    mkNT (RuntimeTelemetryAggregate.rtaTrajMI τ) (RuntimeTelemetryAggregate.rtaEffortCost τ)

  toPerStepNumericRecord : RuntimeTelemetrySchema → PerStepNumericRecord
  toPerStepNumericRecord τ =
    mkPS (λ k → RuntimeTelemetryStep.rtsTrajMI (RuntimeTelemetrySchema.rtStep τ k))
         (λ k → RuntimeTelemetryStep.rtsEffortCost (RuntimeTelemetrySchema.rtStep τ k))

  perStepToNumericTraceRecord : PerStepNumericRecord → Nat → NumericTraceRecord
  perStepToNumericTraceRecord p n =
    mkNT (sumN (PerStepNumericRecord.psStepMI p) n)
         (sumN (PerStepNumericRecord.psStepCost p) n)

  toEmittedTraceSchema : RuntimeTelemetrySchema → EmittedTraceSchema
  toEmittedTraceSchema τ =
    mkEM (λ k →
      mkES (RuntimeTelemetryStep.rtsTrajMI (RuntimeTelemetrySchema.rtStep τ k))
           (RuntimeTelemetryStep.rtsEffortCost (RuntimeTelemetrySchema.rtStep τ k))
           true oneV)

  -- Predicate 1: RuntimeTelemetryAggregateConsistent
  RuntimeTelemetryAggregateConsistent : RuntimeTelemetryAggregate → RolloutModel → Nat → Set
  RuntimeTelemetryAggregateConsistent τ R n =
    (RuntimeTelemetryAggregate.rtaTrajMI τ ≡ cumMI R n) ×
    (RuntimeTelemetryAggregate.rtaEffortCost τ ≡ cumCost R n)

  -- Predicate 2: RuntimeTelemetrySchemaConsistent
  RuntimeTelemetrySchemaConsistent : RuntimeTelemetrySchema → RolloutModel → Nat → Set
  RuntimeTelemetrySchemaConsistent τ R n =
    ∀ k → k < n →
      (RuntimeTelemetryStep.rtsTrajMI (RuntimeTelemetrySchema.rtStep τ k) ≡ RolloutModel.rmMI R k) ×
      (RuntimeTelemetryStep.rtsEffortCost (RuntimeTelemetrySchema.rtStep τ k) ≡ RolloutModel.rmCost R k)

  -- Predicate 3: RuntimeTelemetrySchemaWellFormed
  RuntimeTelemetrySchemaWellFormed : RuntimeTelemetrySchema → RolloutModel → Nat → Set
  RuntimeTelemetrySchemaWellFormed τ R n =
    ∀ k → k < n →
      (zeroV ≤V RuntimeTelemetryStep.rtsTrajMI (RuntimeTelemetrySchema.rtStep τ k)) ×
      ((RuntimeTelemetryStep.rtsTrajMI (RuntimeTelemetrySchema.rtStep τ k) ≤V ln2V) ×
      ((zeroV ≤V RuntimeTelemetryStep.rtsEffortCost (RuntimeTelemetrySchema.rtStep τ k)) ×
      (RuntimeTelemetryStep.rtsEffortCost (RuntimeTelemetrySchema.rtStep τ k) ≤V RolloutModel.rmBitE R)))

  PerStepNumericConsistent : PerStepNumericRecord → RolloutModel → Nat → Set
  PerStepNumericConsistent p R n =
    (∀ k → k < n → PerStepNumericRecord.psStepMI p k ≡ RolloutModel.rmMI R k) ×
    (∀ k → k < n → PerStepNumericRecord.psStepCost p k ≡ RolloutModel.rmCost R k)

  PerStepAggregateConsistent : PerStepNumericRecord → RolloutModel → Nat → Set
  PerStepAggregateConsistent p R n =
    (sumN (PerStepNumericRecord.psStepMI p) n ≡ cumMI R n) ×
    (sumN (PerStepNumericRecord.psStepCost p) n ≡ cumCost R n)

  NumericTraceConsistent : NumericTraceRecord → RolloutModel → Nat → Set
  NumericTraceConsistent nt R n =
    (NumericTraceRecord.ntAggMI nt ≡ cumMI R n) ×
    (NumericTraceRecord.ntAggCost nt ≡ cumCost R n)

  EmittedTraceRolloutConsistent : EmittedTraceSchema → RolloutModel → Nat → Set
  EmittedTraceRolloutConsistent em R n =
    ∀ k → k < n →
      (EmittedStep.esStepMI (EmittedTraceSchema.emStep em k) ≡ RolloutModel.rmMI R k) ×
      (EmittedStep.esStepCost (EmittedTraceSchema.emStep em k) ≡ RolloutModel.rmCost R k)

  traceRecordPolicyUtility : NumericTraceRecord → Val → Val → Val
  traceRecordPolicyUtility nt bitE lam =
    NumericTraceRecord.ntAggMI nt ⊖ (lam ⊗ (NumericTraceRecord.ntAggCost nt ⊘ bitE))

  policyUtility : RolloutModel → Nat → Val → Val → Val
  policyUtility R n bitE lam =
    cumMI R n ⊖ (lam ⊗ (cumCost R n ⊘ bitE))

  ofRolloutSchema : RolloutModel → RuntimeTelemetrySchema
  ofRolloutSchema R = mkRT (λ k → mkRTS (RolloutModel.rmMI R k) (RolloutModel.rmCost R k))

  ofRolloutAggregate : RolloutModel → Nat → RuntimeTelemetryAggregate
  ofRolloutAggregate R n = mkRTA (cumMI R n) (cumCost R n)

  -- 1. telemetrySchemaConsistent_toPerStepConsistent
  telemetrySchemaConsistent-toPerStepConsistent :
    ∀ τ R n → RuntimeTelemetrySchemaConsistent τ R n →
    PerStepNumericConsistent (toPerStepNumericRecord τ) R n
  telemetrySchemaConsistent-toPerStepConsistent _ _ _ h =
    (λ k hk → _×_.fst (h k hk)) , (λ k hk → _×_.snd (h k hk))

  -- 2. telemetrySchemaConsistent_toAggregateConsistent
  telemetrySchemaConsistent-toAggregateConsistent :
    ∀ τ R n → RuntimeTelemetrySchemaConsistent τ R n →
    PerStepAggregateConsistent (toPerStepNumericRecord τ) R n
  telemetrySchemaConsistent-toAggregateConsistent τ R n h =
    let p = telemetrySchemaConsistent-toPerStepConsistent τ R n h in
    sumN-ext _ _ n (_×_.fst p) , sumN-ext _ _ n (_×_.snd p)

  -- 3. telemetrySchemaConsistent_toNumericTraceConsistent
  telemetrySchemaConsistent-toNumericTraceConsistent :
    ∀ τ R n → RuntimeTelemetrySchemaConsistent τ R n →
    NumericTraceConsistent (perStepToNumericTraceRecord (toPerStepNumericRecord τ) n) R n
  telemetrySchemaConsistent-toNumericTraceConsistent =
    telemetrySchemaConsistent-toAggregateConsistent

  -- 4. telemetrySchemaConsistent_toEmittedRolloutConsistent
  telemetrySchemaConsistent-toEmittedRolloutConsistent :
    ∀ τ R n → RuntimeTelemetrySchemaConsistent τ R n →
    EmittedTraceRolloutConsistent (toEmittedTraceSchema τ) R n
  telemetrySchemaConsistent-toEmittedRolloutConsistent _ _ _ h = h

  -- 5. telemetryAggregateConsistent_toNumericTraceConsistent
  telemetryAggregateConsistent-toNumericTraceConsistent :
    ∀ τ R n → RuntimeTelemetryAggregateConsistent τ R n →
    NumericTraceConsistent (toNumericTraceRecordAgg τ) R n
  telemetryAggregateConsistent-toNumericTraceConsistent _ _ _ h = h

  -- 6. telemetrySchemaConsistent_policyUtility_eq
  telemetrySchemaConsistent-policyUtility-eq :
    ∀ τ R n bitE lam → RuntimeTelemetrySchemaConsistent τ R n →
    traceRecordPolicyUtility (perStepToNumericTraceRecord (toPerStepNumericRecord τ) n) bitE lam
      ≡ policyUtility R n bitE lam
  telemetrySchemaConsistent-policyUtility-eq τ R n bitE lam h =
    let c = telemetrySchemaConsistent-toNumericTraceConsistent τ R n h in
    cong₂ (λ m k → m ⊖ (lam ⊗ (k ⊘ bitE))) (_×_.fst c) (_×_.snd c)

  -- 7. telemetryAggregateConsistent_policyUtility_eq
  telemetryAggregateConsistent-policyUtility-eq :
    ∀ τ R n bitE lam → RuntimeTelemetryAggregateConsistent τ R n →
    traceRecordPolicyUtility (toNumericTraceRecordAgg τ) bitE lam
      ≡ policyUtility R n bitE lam
  telemetryAggregateConsistent-policyUtility-eq _ _ _ bitE lam h =
    cong₂ (λ m k → m ⊖ (lam ⊗ (k ⊘ bitE))) (_×_.fst h) (_×_.snd h)

  -- 8. ofRollout_schemaConsistent
  ofRollout-schemaConsistent : ∀ R n → RuntimeTelemetrySchemaConsistent (ofRolloutSchema R) R n
  ofRollout-schemaConsistent _ _ _ _ = refl , refl

  -- 9. ofRollout_aggregateConsistent
  ofRollout-aggregateConsistent : ∀ R n → RuntimeTelemetryAggregateConsistent (ofRolloutAggregate R n) R n
  ofRollout-aggregateConsistent _ _ = refl , refl

  -- 10. telemetrySchemaConsistent_wellFormed
  telemetrySchemaConsistent-wellFormed :
    ∀ τ R n → RuntimeTelemetrySchemaConsistent τ R n →
    RuntimeTelemetrySchemaWellFormed τ R n
  telemetrySchemaConsistent-wellFormed τ R n h k hk =
    let p = h k hk in
    subst≤R (sym≡ (_×_.fst p)) (RolloutModel.rmMINN R k) ,
    (subst≤L (sym≡ (_×_.fst p)) (RolloutModel.rmMILe R k) ,
    (subst≤R (sym≡ (_×_.snd p)) (RolloutModel.rmCostNN R k) ,
     subst≤L (sym≡ (_×_.snd p)) (RolloutModel.rmCostLe R k)))
    where
      sym≡ : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
      sym≡ refl = refl

  -- 11. ofRollout_schemaWellFormed
  ofRollout-schemaWellFormed : ∀ R n → RuntimeTelemetrySchemaWellFormed (ofRolloutSchema R) R n
  ofRollout-schemaWellFormed R n =
    telemetrySchemaConsistent-wellFormed (ofRolloutSchema R) R n (ofRollout-schemaConsistent R n)

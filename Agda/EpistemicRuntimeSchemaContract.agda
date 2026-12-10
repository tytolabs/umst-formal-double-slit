-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
-- UMST-Formal-Double-Slit — EpistemicRuntimeSchemaContract (Agda --safe twin).

{-# OPTIONS --safe #-}

module EpistemicRuntimeSchemaContract where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Equality using (_≡_; refl)

record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

cong≡ : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong≡ f refl = refl

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x₁ x₂ : A} {y₁ y₂ : B} →
        x₁ ≡ x₂ → y₁ ≡ y₂ → f x₁ y₁ ≡ f x₂ y₂
cong₂ f refl refl = refl

data _<_ : Nat → Nat → Set where
  z<s : ∀ {n} → zero < suc n
  s<s : ∀ {m n} → m < n → suc m < suc n

<-suc : ∀ {k m} → k < m → k < suc m
<-suc z<s     = z<s
<-suc (s<s p) = s<s (<-suc p)

<-refl-suc : ∀ (m : Nat) → m < suc m
<-refl-suc zero    = z<s
<-refl-suc (suc m) = s<s (<-refl-suc m)

record _≤_ (a b : Nat) : Set where
  constructor mk≤
  field
    slack : Nat
    proof : a + slack ≡ b

zero≤ : ∀ (n : Nat) → zero ≤ n
zero≤ n = mk≤ n refl

≤-refl : ∀ (n : Nat) → n ≤ n
≤-refl n = mk≤ zero (add-zero-r n)
  where
    add-zero-r : ∀ (k : Nat) → k + zero ≡ k
    add-zero-r zero    = refl
    add-zero-r (suc k) = cong≡ suc (add-zero-r k)

sum-first : (Nat → Nat) → Nat → Nat
sum-first f zero    = zero
sum-first f (suc m) = sum-first f m + f m

sum-first-ext : ∀ (f g : Nat → Nat) (n : Nat) →
                ((k : Nat) → k < n → f k ≡ g k) →
                sum-first f n ≡ sum-first g n
sum-first-ext f g zero    _    = refl
sum-first-ext f g (suc m) hext =
  cong₂ _+_
    (sum-first-ext f g m (λ k hk → hext k (<-suc hk)))
    (hext m (<-refl-suc m))

record EmittedStepRecord : Set where
  constructor mkEmittedStep
  field
    stepMI : Nat
    stepCost : Nat
    thermodynamicAdmissible : Bool
    confidence : Nat

record EmittedTraceSchema : Set where
  constructor mkEmittedTrace
  field
    step : Nat → EmittedStepRecord

record PerStepNumericRecord : Set where
  constructor mkPerStepNumeric
  field
    ps-stepMI : Nat → Nat
    ps-stepCost : Nat → Nat

record NumericTraceRecord : Set where
  constructor mkNumericTrace
  field
    nt-aggMI : Nat
    nt-aggCost : Nat

record RolloutSpec : Set where
  constructor mkRolloutSpec
  field
    ln2Bound : Nat
    bitEnergy : Nat
    rs-stepMI : Nat → Nat
    rs-stepCost : Nat → Nat
    rs-stepMI-le-ln2 : (k : Nat) → rs-stepMI k ≤ ln2Bound
    rs-stepCost-le-bit : (k : Nat) → rs-stepCost k ≤ bitEnergy

toPerStepNumericRecord : EmittedTraceSchema → PerStepNumericRecord
toPerStepNumericRecord tau =
  mkPerStepNumeric
    (λ k → EmittedStepRecord.stepMI (EmittedTraceSchema.step tau k))
    (λ k → EmittedStepRecord.stepCost (EmittedTraceSchema.step tau k))

toNumericTraceRecord : Nat → PerStepNumericRecord → NumericTraceRecord
toNumericTraceRecord n r =
  mkNumericTrace
    (sum-first (PerStepNumericRecord.ps-stepMI r) n)
    (sum-first (PerStepNumericRecord.ps-stepCost r) n)

ofRollout : RolloutSpec → EmittedTraceSchema
ofRollout rs =
  mkEmittedTrace (λ k → mkEmittedStep (RolloutSpec.rs-stepMI rs k) (RolloutSpec.rs-stepCost rs k) true 1)

EmittedTraceWellFormed : Nat → RolloutSpec → EmittedTraceSchema → Set
EmittedTraceWellFormed n rs tau =
  (k : Nat) → k < n →
    (zero ≤ EmittedStepRecord.stepMI (EmittedTraceSchema.step tau k)) ×
    ((EmittedStepRecord.stepMI (EmittedTraceSchema.step tau k) ≤ RolloutSpec.ln2Bound rs) ×
     ((zero ≤ EmittedStepRecord.stepCost (EmittedTraceSchema.step tau k)) ×
      ((EmittedStepRecord.stepCost (EmittedTraceSchema.step tau k) ≤ RolloutSpec.bitEnergy rs) ×
       ((zero ≤ EmittedStepRecord.confidence (EmittedTraceSchema.step tau k)) ×
        (EmittedStepRecord.confidence (EmittedTraceSchema.step tau k) ≤ 1)))))

EmittedTraceRolloutConsistent : Nat → RolloutSpec → EmittedTraceSchema → Set
EmittedTraceRolloutConsistent n rs tau =
  (k : Nat) → k < n →
    (EmittedStepRecord.stepMI (EmittedTraceSchema.step tau k) ≡ RolloutSpec.rs-stepMI rs k) ×
    (EmittedStepRecord.stepCost (EmittedTraceSchema.step tau k) ≡ RolloutSpec.rs-stepCost rs k)

PerStepNumericConsistent : Nat → RolloutSpec → PerStepNumericRecord → Set
PerStepNumericConsistent n rs r =
  ((k : Nat) → k < n → PerStepNumericRecord.ps-stepMI r k ≡ RolloutSpec.rs-stepMI rs k) ×
  ((k : Nat) → k < n → PerStepNumericRecord.ps-stepCost r k ≡ RolloutSpec.rs-stepCost rs k)

PerStepAggregateConsistent : Nat → RolloutSpec → PerStepNumericRecord → Set
PerStepAggregateConsistent n rs r =
  (sum-first (PerStepNumericRecord.ps-stepMI r) n ≡ sum-first (RolloutSpec.rs-stepMI rs) n) ×
  (sum-first (PerStepNumericRecord.ps-stepCost r) n ≡ sum-first (RolloutSpec.rs-stepCost rs) n)

NumericTraceConsistent : Nat → RolloutSpec → NumericTraceRecord → Set
NumericTraceConsistent n rs tr =
  (NumericTraceRecord.nt-aggMI tr ≡ sum-first (RolloutSpec.rs-stepMI rs) n) ×
  (NumericTraceRecord.nt-aggCost tr ≡ sum-first (RolloutSpec.rs-stepCost rs) n)

traceRecordPolicyUtility : NumericTraceRecord → Nat → Nat × Nat
traceRecordPolicyUtility tr lam = NumericTraceRecord.nt-aggMI tr , (lam * NumericTraceRecord.nt-aggCost tr)

policyUtility : RolloutSpec → Nat → Nat → Nat × Nat
policyUtility rs n lam = sum-first (RolloutSpec.rs-stepMI rs) n , (lam * sum-first (RolloutSpec.rs-stepCost rs) n)

emittedRolloutConsistent-toPerStepConsistent :
  ∀ (n : Nat) (rs : RolloutSpec) (tau : EmittedTraceSchema) →
    EmittedTraceRolloutConsistent n rs tau →
    PerStepNumericConsistent n rs (toPerStepNumericRecord tau)
emittedRolloutConsistent-toPerStepConsistent n rs tau h =
  (λ k hk → _×_.fst (h k hk)) , (λ k hk → _×_.snd (h k hk))

emittedRolloutConsistent-toAggregateConsistent :
  ∀ (n : Nat) (rs : RolloutSpec) (tau : EmittedTraceSchema) →
    EmittedTraceRolloutConsistent n rs tau →
    PerStepAggregateConsistent n rs (toPerStepNumericRecord tau)
emittedRolloutConsistent-toAggregateConsistent n rs tau h =
  let p = emittedRolloutConsistent-toPerStepConsistent n rs tau h in
  sum-first-ext _ _ n (_×_.fst p) , sum-first-ext _ _ n (_×_.snd p)

emittedRolloutConsistent-toNumericTraceConsistent :
  ∀ (n : Nat) (rs : RolloutSpec) (tau : EmittedTraceSchema) →
    EmittedTraceRolloutConsistent n rs tau →
    NumericTraceConsistent n rs (toNumericTraceRecord n (toPerStepNumericRecord tau))
emittedRolloutConsistent-toNumericTraceConsistent =
  emittedRolloutConsistent-toAggregateConsistent

emittedRolloutConsistent-policyUtility-eq :
  ∀ (n : Nat) (rs : RolloutSpec) (tau : EmittedTraceSchema) (lam : Nat) →
    EmittedTraceRolloutConsistent n rs tau →
    traceRecordPolicyUtility (toNumericTraceRecord n (toPerStepNumericRecord tau)) lam ≡
    policyUtility rs n lam
emittedRolloutConsistent-policyUtility-eq n rs tau lam h =
  let p = emittedRolloutConsistent-toNumericTraceConsistent n rs tau h in
  cong₂ _,_ (_×_.fst p) (cong≡ (lam *_) (_×_.snd p))

ofRollout-rolloutConsistent :
  ∀ (n : Nat) (rs : RolloutSpec) →
    EmittedTraceRolloutConsistent n rs (ofRollout rs)
ofRollout-rolloutConsistent _ _ _ _ = refl , refl

ofRollout-wellFormed :
  ∀ (n : Nat) (rs : RolloutSpec) →
    EmittedTraceWellFormed n rs (ofRollout rs)
ofRollout-wellFormed _ rs k _ =
  zero≤ _ , (RolloutSpec.rs-stepMI-le-ln2 rs k ,
    (zero≤ _ , (RolloutSpec.rs-stepCost-le-bit rs k ,
      (zero≤ 1 , ≤-refl 1))))

ofRollout-numericTraceConsistent :
  ∀ (n : Nat) (rs : RolloutSpec) →
    NumericTraceConsistent n rs (toNumericTraceRecord n (toPerStepNumericRecord (ofRollout rs)))
ofRollout-numericTraceConsistent n rs =
  emittedRolloutConsistent-toNumericTraceConsistent n rs (ofRollout rs) (ofRollout-rolloutConsistent n rs)

ofRollout-policyUtility-eq :
  ∀ (n : Nat) (rs : RolloutSpec) (lam : Nat) →
    traceRecordPolicyUtility (toNumericTraceRecord n (toPerStepNumericRecord (ofRollout rs))) lam ≡
    policyUtility rs n lam
ofRollout-policyUtility-eq n rs lam =
  emittedRolloutConsistent-policyUtility-eq n rs (ofRollout rs) lam (ofRollout-rolloutConsistent n rs)

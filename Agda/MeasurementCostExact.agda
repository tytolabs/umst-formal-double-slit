-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --safe #-}

-- | Constructive Agda twin of Lean/MeasurementCost.lean (all 10 theorems).
module MeasurementCostExact where

open import Data.Nat using (ℕ; zero; suc)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _≤_; _<_; nonNegative)
import Data.Rational.Properties as ℚP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; subst)
  renaming (trans to ≡-trans)

natToQ : ℕ → ℚ
natToQ zero    = 0ℚ
natToQ (suc n) = natToQ n + 1ℚ

record MeasScale : Set where
  field
    kBln2     : ℚ
    kBln2-pos : 0ℚ < kBln2

module MeasCostLaws (S : MeasScale) where
  open MeasScale S

  mul-nn : ∀ {x y : ℚ} → 0ℚ ≤ x → 0ℚ ≤ y → 0ℚ ≤ x * y
  mul-nn {x} hx hy =
    subst (_≤ x * _) (ℚP.*-zeroʳ x) (ℚP.*-monoˡ-≤-nonNeg x {{nonNegative hx}} hy)

  landauerBitEnergy : ℚ → ℚ
  landauerBitEnergy T = kBln2 * T

  landauerBitEnergy-nonneg : ∀ T → 0ℚ ≤ T → 0ℚ ≤ landauerBitEnergy T
  landauerBitEnergy-nonneg _ hT = mul-nn (ℚP.<⇒≤ kBln2-pos) hT

  data PathProbe : Set where
    nullProbe : PathProbe
    whichPath : PathProbe

  record QubitState : Set where
    constructor mkQS
    field
      pathBits    : ℚ
      pathBits-nn : 0ℚ ≤ pathBits
      pathBits-le : pathBits ≤ 1ℚ

  applyWhichPathChannel : QubitState → QubitState
  applyWhichPathChannel rho = rho

  landauerCostDiagonal : QubitState → ℚ → ℚ
  landauerCostDiagonal rho T = landauerBitEnergy T * QubitState.pathBits rho

  measurementCost : PathProbe → QubitState → ℚ → ℚ
  measurementCost nullProbe _   _ = 0ℚ
  measurementCost whichPath rho T = landauerCostDiagonal rho T

  historyCost : (ℕ → PathProbe) → (ℕ → QubitState) → ℕ → ℚ → ℚ
  historyCost _      _   zero    _ = 0ℚ
  historyCost probes rho (suc k) T = historyCost probes rho k T + measurementCost (probes k) (rho k) T

  whichPathRollout : QubitState → ℕ → QubitState
  whichPathRollout rho zero    = rho
  whichPathRollout rho (suc k) = applyWhichPathChannel (whichPathRollout rho k)

  -- ---- All 10 Theorems ----

  measurementCost-nonneg : ∀ p rho T → 0ℚ ≤ T → 0ℚ ≤ measurementCost p rho T
  measurementCost-nonneg nullProbe _   _ _  = ℚP.≤-refl
  measurementCost-nonneg whichPath rho T hT =
    mul-nn (landauerBitEnergy-nonneg T hT) (QubitState.pathBits-nn rho)

  measurementCost-null : ∀ rho T → measurementCost nullProbe rho T ≡ 0ℚ
  measurementCost-null _ _ = refl

  measurementCost-whichPath : ∀ rho T → measurementCost whichPath rho T ≡ landauerCostDiagonal rho T
  measurementCost-whichPath _ _ = refl

  measurementCost-le-landauerBitEnergy : ∀ p rho T → 0ℚ ≤ T →
    measurementCost p rho T ≤ landauerBitEnergy T
  measurementCost-le-landauerBitEnergy nullProbe _   T hT = landauerBitEnergy-nonneg T hT
  measurementCost-le-landauerBitEnergy whichPath rho T hT =
    subst (landauerBitEnergy T * QubitState.pathBits rho ≤_)
      (ℚP.*-identityʳ (landauerBitEnergy T))
      (ℚP.*-monoˡ-≤-nonNeg (landauerBitEnergy T) {{nonNegative (landauerBitEnergy-nonneg T hT)}} (QubitState.pathBits-le rho))

  measurementCost-whichPath-channel-invariant : ∀ rho T →
    measurementCost whichPath (applyWhichPathChannel rho) T ≡ measurementCost whichPath rho T
  measurementCost-whichPath-channel-invariant _ _ = refl

  historyCost-nonneg : ∀ probes rho n T → 0ℚ ≤ T → 0ℚ ≤ historyCost probes rho n T
  historyCost-nonneg _      _   zero    _ _  = ℚP.≤-refl
  historyCost-nonneg probes rho (suc k) T hT =
    subst (_≤ historyCost probes rho k T + measurementCost (probes k) (rho k) T)
      (ℚP.+-identityˡ 0ℚ)
      (ℚP.+-mono-≤ (historyCost-nonneg probes rho k T hT) (measurementCost-nonneg (probes k) (rho k) T hT))

  historyCost-le : ∀ probes rho n T → 0ℚ ≤ T →
    historyCost probes rho n T ≤ natToQ n * landauerBitEnergy T
  historyCost-le _      _   zero    T _  = ℚP.≤-reflexive (sym (ℚP.*-zeroˡ (landauerBitEnergy T)))
  historyCost-le probes rho (suc k) T hT =
    let step = ℚP.+-mono-≤ (historyCost-le probes rho k T hT)
                           (measurementCost-le-landauerBitEnergy (probes k) (rho k) T hT)
        eq   = ≡-trans (cong (natToQ k * landauerBitEnergy T +_) (sym (ℚP.*-identityˡ (landauerBitEnergy T))))
                       (sym (ℚP.*-distribʳ-+ (landauerBitEnergy T) (natToQ k) 1ℚ))
    in subst (historyCost probes rho (suc k) T ≤_) eq step

  historyCost-null : ∀ rho n T → historyCost (λ _ → nullProbe) rho n T ≡ 0ℚ
  historyCost-null _   zero    _ = refl
  historyCost-null rho (suc k) T =
    ≡-trans (cong (_+ 0ℚ) (historyCost-null rho k T)) (ℚP.+-identityʳ 0ℚ)

  measurementCost-whichPathRollout : ∀ rho T k →
    measurementCost whichPath (whichPathRollout rho k) T ≡ measurementCost whichPath rho T
  measurementCost-whichPathRollout _   _ zero    = refl
  measurementCost-whichPathRollout rho T (suc k) = measurementCost-whichPathRollout rho T k

  historyCost-whichPath-repeat : ∀ rho n T →
    historyCost (λ _ → whichPath) (whichPathRollout rho) n T ≡
      natToQ n * measurementCost whichPath rho T
  historyCost-whichPath-repeat rho zero    T = sym (ℚP.*-zeroˡ (measurementCost whichPath rho T))
  historyCost-whichPath-repeat rho (suc k) T =
    let ih = historyCost-whichPath-repeat rho k T
        c0 = measurementCost whichPath rho T
        s1 = ≡-trans (cong (_+ measurementCost whichPath (whichPathRollout rho k) T) ih)
                     (cong (natToQ k * c0 +_) (measurementCost-whichPathRollout rho T k))
        s2 = ≡-trans (cong (natToQ k * c0 +_) (sym (ℚP.*-identityˡ c0)))
                     (sym (ℚP.*-distribʳ-+ c0 (natToQ k) 1ℚ))
    in ≡-trans s1 s2

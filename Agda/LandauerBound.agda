-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --safe #-}

-- | Constructive Agda twin of Lean/LandauerBound.lean (all 19 theorems).
module LandauerBound where

open import Data.Product using (_×_; _,_)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _-_; _≤_; _<_; nonNegative; positive)
import Data.Rational.Properties as ℚP
open import Data.Rational.Solver using (module +-*-Solver)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; subst)
  renaming (trans to ≡-trans)

open +-*-Solver

record BoundConsts : Set where
  field
    kBln2      : ℚ
    ln2        : ℚ
    invLn2     : ℚ
    kBln2-pos  : 0ℚ < kBln2
    ln2-pos    : 0ℚ < ln2
    invLn2-pos : 0ℚ < invLn2
    ln2-inv    : ln2 * invLn2 ≡ 1ℚ

module LandauerBoundLaws (C : BoundConsts) where
  open BoundConsts C

  mul-nn : ∀ {x y : ℚ} → 0ℚ ≤ x → 0ℚ ≤ y → 0ℚ ≤ x * y
  mul-nn {x} hx hy =
    subst (_≤ x * _) (ℚP.*-zeroʳ x) (ℚP.*-monoˡ-≤-nonNeg x {{nonNegative hx}} hy)

  log-two-pos : 0ℚ < ln2
  log-two-pos = ln2-pos

  landauerBitEnergy : ℚ → ℚ
  landauerBitEnergy T = kBln2 * T

  landauerBitEnergy-nonneg : ∀ T → 0ℚ ≤ T → 0ℚ ≤ landauerBitEnergy T
  landauerBitEnergy-nonneg _ hT = mul-nn (ℚP.<⇒≤ kBln2-pos) hT

  infoEnergyLowerBound : ℚ → ℚ → ℚ
  infoEnergyLowerBound bits T = landauerBitEnergy T * bits

  record QubitDiag : Set where
    constructor mkQD
    field
      vnNats   : ℚ
      vnNN     : 0ℚ ≤ vnNats
      vnLeLn2  : vnNats ≤ ln2

  record NDiag (lnN : ℚ) : Set where
    constructor mkND
    field
      vnNats  : ℚ
      vnNN    : 0ℚ ≤ vnNats
      vnLeLnN : vnNats ≤ lnN

  pathEntropyBits : QubitDiag → ℚ
  pathEntropyBits rho = QubitDiag.vnNats rho * invLn2

  pathEntropyBits-n : ∀ {lnN} → NDiag lnN → ℚ
  pathEntropyBits-n rho = NDiag.vnNats rho * invLn2

  logb2 : ℚ → ℚ
  logb2 lnN = lnN * invLn2

  landauerCostDiagonal : QubitDiag → ℚ → ℚ
  landauerCostDiagonal rho T = infoEnergyLowerBound (pathEntropyBits rho) T

  landauerCostDiagonal-n : ∀ {lnN} → NDiag lnN → ℚ → ℚ
  landauerCostDiagonal-n rho T = infoEnergyLowerBound (pathEntropyBits-n rho) T

  applyWhichPath : QubitDiag → QubitDiag
  applyWhichPath rho = rho

  qubitAsN2 : QubitDiag → NDiag ln2
  qubitAsN2 rho = mkND (QubitDiag.vnNats rho) (QubitDiag.vnNN rho) (QubitDiag.vnLeLn2 rho)

  residualCoherenceCapacity : QubitDiag → ℚ
  residualCoherenceCapacity rho = 1ℚ - pathEntropyBits rho

  residualCoherenceCapacity-n : ∀ {lnN} → ℚ → NDiag lnN → ℚ
  residualCoherenceCapacity-n invLogb2N rho = 1ℚ - pathEntropyBits-n rho * invLogb2N

  record ErasureProcess (T : ℚ) : Set where
    constructor mkEP
    field
      initial        : QubitDiag
      dissipatedHeat : ℚ
      secondLaw      : landauerCostDiagonal initial T ≤ dissipatedHeat

  -- ---- Remaining 18 Theorems ----

  pathEntropyBits-nonneg : ∀ rho → 0ℚ ≤ pathEntropyBits rho
  pathEntropyBits-nonneg rho = mul-nn (QubitDiag.vnNN rho) (ℚP.<⇒≤ invLn2-pos)

  pathEntropyBits-le-one : ∀ rho → pathEntropyBits rho ≤ 1ℚ
  pathEntropyBits-le-one rho =
    subst (pathEntropyBits rho ≤_) ln2-inv
      (ℚP.*-monoʳ-≤-nonNeg invLn2 {{nonNegative (ℚP.<⇒≤ invLn2-pos)}} (QubitDiag.vnLeLn2 rho))

  pathEntropyBits-n-nonneg : ∀ {lnN} (rho : NDiag lnN) → 0ℚ ≤ pathEntropyBits-n rho
  pathEntropyBits-n-nonneg rho = mul-nn (NDiag.vnNN rho) (ℚP.<⇒≤ invLn2-pos)

  pathEntropyBits-n-le-logb-two : ∀ {lnN} (rho : NDiag lnN) → pathEntropyBits-n rho ≤ logb2 lnN
  pathEntropyBits-n-le-logb-two rho =
    ℚP.*-monoʳ-≤-nonNeg invLn2 {{nonNegative (ℚP.<⇒≤ invLn2-pos)}} (NDiag.vnLeLnN rho)

  landauerCostDiagonal-n-nonneg : ∀ {lnN} (rho : NDiag lnN) T → 0ℚ ≤ T → 0ℚ ≤ landauerCostDiagonal-n rho T
  landauerCostDiagonal-n-nonneg rho T hT = mul-nn (landauerBitEnergy-nonneg T hT) (pathEntropyBits-n-nonneg rho)

  landauerCostDiagonal-n-le-logb-landauerBitEnergy : ∀ {lnN} (rho : NDiag lnN) T → 0ℚ ≤ T →
    landauerCostDiagonal-n rho T ≤ landauerBitEnergy T * logb2 lnN
  landauerCostDiagonal-n-le-logb-landauerBitEnergy rho T hT =
    ℚP.*-monoˡ-≤-nonNeg (landauerBitEnergy T) {{nonNegative (landauerBitEnergy-nonneg T hT)}}
      (pathEntropyBits-n-le-logb-two rho)

  pathEntropyBits-n-qubit-eq : ∀ rho → pathEntropyBits-n (qubitAsN2 rho) ≡ pathEntropyBits rho
  pathEntropyBits-n-qubit-eq _ = refl

  landauerCostDiagonal-nonneg : ∀ rho T → 0ℚ ≤ T → 0ℚ ≤ landauerCostDiagonal rho T
  landauerCostDiagonal-nonneg rho T hT = mul-nn (landauerBitEnergy-nonneg T hT) (pathEntropyBits-nonneg rho)

  landauerCostDiagonal-le-landauerBitEnergy : ∀ rho T → 0ℚ ≤ T →
    landauerCostDiagonal rho T ≤ landauerBitEnergy T
  landauerCostDiagonal-le-landauerBitEnergy rho T hT =
    subst (landauerCostDiagonal rho T ≤_) (ℚP.*-identityʳ (landauerBitEnergy T))
      (ℚP.*-monoˡ-≤-nonNeg (landauerBitEnergy T) {{nonNegative (landauerBitEnergy-nonneg T hT)}}
        (pathEntropyBits-le-one rho))

  landauerCostDiagonal-whichPathInvariant : ∀ rho T →
    landauerCostDiagonal (applyWhichPath rho) T ≡ landauerCostDiagonal rho T
  landauerCostDiagonal-whichPathInvariant _ _ = refl

  landauerCostDiagonal-n-qubit-eq : ∀ rho T →
    landauerCostDiagonal-n (qubitAsN2 rho) T ≡ landauerCostDiagonal rho T
  landauerCostDiagonal-n-qubit-eq _ _ = refl

  principle-of-maximal-information-collapse : ∀ rho →
    (0ℚ ≤ residualCoherenceCapacity rho) × (residualCoherenceCapacity rho ≤ 1ℚ)
  principle-of-maximal-information-collapse rho =
    let h1 = pathEntropyBits-le-one rho
        h0 = pathEntropyBits-nonneg rho
        lo = subst (_≤ 1ℚ - pathEntropyBits rho) (ℚP.+-inverseʳ 1ℚ)
               (ℚP.+-monoʳ-≤ 1ℚ (ℚP.neg-antimono-≤ h1))
        hi = subst (1ℚ - pathEntropyBits rho ≤_) (ℚP.+-identityʳ 1ℚ)
               (ℚP.+-monoʳ-≤ 1ℚ (ℚP.neg-antimono-≤ h0))
    in lo , hi

  maximal-extraction-collapses-coherence : ∀ rho → pathEntropyBits rho ≡ 1ℚ →
    residualCoherenceCapacity rho ≡ 0ℚ
  maximal-extraction-collapses-coherence rho h =
    ≡-trans (cong (1ℚ -_) h) (ℚP.+-inverseʳ 1ℚ)

  null-extraction-preserves-coherence : ∀ rho → pathEntropyBits rho ≡ 0ℚ →
    residualCoherenceCapacity rho ≡ 1ℚ
  null-extraction-preserves-coherence rho h =
    ≡-trans (cong (1ℚ -_) h) (ℚP.+-identityʳ 1ℚ)

  principle-of-maximal-information-collapse-n : ∀ {lnN} (invLogb : ℚ) (rho : NDiag lnN) →
    0ℚ < invLogb → logb2 lnN * invLogb ≡ 1ℚ →
    (0ℚ ≤ residualCoherenceCapacity-n invLogb rho) × (residualCoherenceCapacity-n invLogb rho ≤ 1ℚ)
  principle-of-maximal-information-collapse-n invLogb rho hpos hinv =
    let h0 = mul-nn (pathEntropyBits-n-nonneg rho) (ℚP.<⇒≤ hpos)
        h1 = subst (pathEntropyBits-n rho * invLogb ≤_) hinv
               (ℚP.*-monoʳ-≤-nonNeg invLogb {{nonNegative (ℚP.<⇒≤ hpos)}} (pathEntropyBits-n-le-logb-two rho))
        lo = subst (_≤ 1ℚ - pathEntropyBits-n rho * invLogb) (ℚP.+-inverseʳ 1ℚ)
               (ℚP.+-monoʳ-≤ 1ℚ (ℚP.neg-antimono-≤ h1))
        hi = subst (1ℚ - pathEntropyBits-n rho * invLogb ≤_) (ℚP.+-identityʳ 1ℚ)
               (ℚP.+-monoʳ-≤ 1ℚ (ℚP.neg-antimono-≤ h0))
    in lo , hi

  residualCoherenceCapacity-n-qubit-eq : ∀ rho →
    residualCoherenceCapacity-n 1ℚ (qubitAsN2 rho) ≡ residualCoherenceCapacity rho
  residualCoherenceCapacity-n-qubit-eq rho =
    cong (1ℚ -_) (ℚP.*-identityʳ (pathEntropyBits rho))

  landauerCost-eq-bitEnergy-times-extracted : ∀ rho T →
    landauerCostDiagonal rho T ≡ landauerBitEnergy T * (1ℚ - residualCoherenceCapacity rho)
  landauerCost-eq-bitEnergy-times-extracted rho T =
    cong (landauerBitEnergy T *_)
      (sym (solve 1 (λ x → con 1ℚ :- (con 1ℚ :- x) := x) refl (pathEntropyBits rho)))

  erasure-dissipation-nonneg : ∀ T → 0ℚ ≤ T → (proc : ErasureProcess T) →
    0ℚ ≤ ErasureProcess.dissipatedHeat proc
  erasure-dissipation-nonneg T hT proc =
    ℚP.≤-trans (landauerCostDiagonal-nonneg (ErasureProcess.initial proc) T hT) (ErasureProcess.secondLaw proc)

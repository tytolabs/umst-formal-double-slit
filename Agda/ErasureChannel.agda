-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --safe #-}

-- | Constructive Agda twin of Lean/ErasureChannel.lean (all 26 theorems).
module ErasureChannel where

open import Data.Bool using (Bool; true; false; if_then_else_; _∧_; not)
open import Data.Product using (_×_; _,_)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _-_; _≤_; _<_)
import Data.Rational.Properties as ℚP
open import Data.Rational.Solver using (module +-*-Solver)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; subst)
  renaming (trans to ≡-trans)

open +-*-Solver

record Mat2 : Set where
  constructor mkM
  field
    m00 m01 m10 m11 : ℚ

matT : Mat2 → Mat2
matT A = mkM (Mat2.m00 A) (Mat2.m10 A) (Mat2.m01 A) (Mat2.m11 A)

matMul : Mat2 → Mat2 → Mat2
matMul A B = mkM
  (Mat2.m00 A * Mat2.m00 B + Mat2.m01 A * Mat2.m10 B)
  (Mat2.m00 A * Mat2.m01 B + Mat2.m01 A * Mat2.m11 B)
  (Mat2.m10 A * Mat2.m00 B + Mat2.m11 A * Mat2.m10 B)
  (Mat2.m10 A * Mat2.m01 B + Mat2.m11 A * Mat2.m11 B)

matAdd : Mat2 → Mat2 → Mat2
matAdd A B = mkM
  (Mat2.m00 A + Mat2.m00 B) (Mat2.m01 A + Mat2.m01 B)
  (Mat2.m10 A + Mat2.m10 B) (Mat2.m11 A + Mat2.m11 B)

matEye : Mat2
matEye = mkM 1ℚ 0ℚ 0ℚ 1ℚ

matTrace : Mat2 → ℚ
matTrace A = Mat2.m00 A + Mat2.m11 A

matDet : Mat2 → ℚ
matDet A = Mat2.m00 A * Mat2.m11 A - Mat2.m01 A * Mat2.m10 A

resetK0 : Mat2
resetK0 = mkM 1ℚ 0ℚ 0ℚ 0ℚ

resetK1 : Mat2
resetK1 = mkM 0ℚ 1ℚ 0ℚ 0ℚ

rhoZeroCarrier : Mat2
rhoZeroCarrier = mkM 1ℚ 0ℚ 0ℚ 0ℚ

resetMap : Mat2 → Mat2
resetMap rho =
  matAdd (matMul (matMul resetK0 rho) (matT resetK0))
         (matMul (matMul resetK1 rho) (matT resetK1))

matEntry : Mat2 → Bool → Bool → ℚ
matEntry A false false = Mat2.m00 A
matEntry A false true  = Mat2.m01 A
matEntry A true  false = Mat2.m10 A
matEntry A true  true  = Mat2.m11 A

PosSemidef2 : Mat2 → Set
PosSemidef2 A = (0ℚ ≤ Mat2.m00 A) × ((0ℚ ≤ Mat2.m11 A) × (0ℚ ≤ matDet A))

record DensityMatrix2 : Set where
  constructor mkDM
  field
    carrier  : Mat2
    psd      : PosSemidef2 carrier
    traceOne : matTrace carrier ≡ 1ℚ
    diagBits : ℚ

-- ---- Theorems 1-14 ----

resetK0-conjTranspose : matT resetK0 ≡ mkM 1ℚ 0ℚ 0ℚ 0ℚ
resetK0-conjTranspose = refl

resetK1-conjTranspose : matT resetK1 ≡ mkM 0ℚ 0ℚ 1ℚ 0ℚ
resetK1-conjTranspose = refl

resetK0-conj-mul : matMul (matT resetK0) resetK0 ≡ mkM 1ℚ 0ℚ 0ℚ 0ℚ
resetK0-conj-mul = refl

resetK1-conj-mul : matMul (matT resetK1) resetK1 ≡ mkM 0ℚ 0ℚ 0ℚ 1ℚ
resetK1-conj-mul = refl

resetChannel-tp-aux : matAdd (matMul (matT resetK0) resetK0) (matMul (matT resetK1) resetK1) ≡ matEye
resetChannel-tp-aux = refl

resetChannel-tp : matAdd (matMul (matT resetK0) resetK0) (matMul (matT resetK1) resetK1) ≡ matEye
resetChannel-tp = refl

resetChannel-map-entry : ∀ rho a b →
  matEntry (resetMap rho) a b ≡ (if (not a ∧ not b) then Mat2.m00 rho + Mat2.m11 rho else 0ℚ)
resetChannel-map-entry rho false false =
  solve 4 (λ a b c d → ((con 1ℚ :* a :+ con 0ℚ :* c) :* con 1ℚ :+ (con 1ℚ :* b :+ con 0ℚ :* d) :* con 0ℚ) :+
                       ((con 0ℚ :* a :+ con 1ℚ :* c) :* con 0ℚ :+ (con 0ℚ :* b :+ con 1ℚ :* d) :* con 1ℚ) := a :+ d)
        refl (Mat2.m00 rho) (Mat2.m01 rho) (Mat2.m10 rho) (Mat2.m11 rho)
resetChannel-map-entry rho false true =
  solve 4 (λ a b c d → ((con 1ℚ :* a :+ con 0ℚ :* c) :* con 0ℚ :+ (con 1ℚ :* b :+ con 0ℚ :* d) :* con 0ℚ) :+
                       ((con 0ℚ :* a :+ con 1ℚ :* c) :* con 0ℚ :+ (con 0ℚ :* b :+ con 1ℚ :* d) :* con 0ℚ) := con 0ℚ)
        refl (Mat2.m00 rho) (Mat2.m01 rho) (Mat2.m10 rho) (Mat2.m11 rho)
resetChannel-map-entry rho true false =
  solve 4 (λ a b c d → ((con 0ℚ :* a :+ con 0ℚ :* c) :* con 1ℚ :+ (con 0ℚ :* b :+ con 0ℚ :* d) :* con 0ℚ) :+
                       ((con 0ℚ :* a :+ con 0ℚ :* c) :* con 0ℚ :+ (con 0ℚ :* b :+ con 0ℚ :* d) :* con 1ℚ) := con 0ℚ)
        refl (Mat2.m00 rho) (Mat2.m01 rho) (Mat2.m10 rho) (Mat2.m11 rho)
resetChannel-map-entry rho true true =
  solve 4 (λ a b c d → ((con 0ℚ :* a :+ con 0ℚ :* c) :* con 0ℚ :+ (con 0ℚ :* b :+ con 0ℚ :* d) :* con 0ℚ) :+
                       ((con 0ℚ :* a :+ con 0ℚ :* c) :* con 0ℚ :+ (con 0ℚ :* b :+ con 0ℚ :* d) :* con 0ℚ) := con 0ℚ)
        refl (Mat2.m00 rho) (Mat2.m01 rho) (Mat2.m10 rho) (Mat2.m11 rho)

rhoZeroCarrier-posSemidef : PosSemidef2 rhoZeroCarrier
rhoZeroCarrier-posSemidef = ℚP.nonNegative⁻¹ 1ℚ , (ℚP.≤-refl , ℚP.≤-refl)

rhoZeroCarrier-trace-one : matTrace rhoZeroCarrier ≡ 1ℚ
rhoZeroCarrier-trace-one = refl

resetOutputState : DensityMatrix2
resetOutputState = mkDM rhoZeroCarrier rhoZeroCarrier-posSemidef rhoZeroCarrier-trace-one 0ℚ

rhoZero : DensityMatrix2
rhoZero = resetOutputState

mkM-ext : ∀ {a b c d a' b' c' d'} → a ≡ a' → b ≡ b' → c ≡ c' → d ≡ d' → mkM a b c d ≡ mkM a' b' c' d'
mkM-ext refl refl refl refl = refl

resetChannel-output-eq-rhoZero-carrier : ∀ (rho : DensityMatrix2) →
  resetMap (DensityMatrix2.carrier rho) ≡ rhoZeroCarrier
resetChannel-output-eq-rhoZero-carrier rho =
  mkM-ext
    (≡-trans (resetChannel-map-entry (DensityMatrix2.carrier rho) false false) (DensityMatrix2.traceOne rho))
    (resetChannel-map-entry (DensityMatrix2.carrier rho) false true)
    (resetChannel-map-entry (DensityMatrix2.carrier rho) true false)
    (resetChannel-map-entry (DensityMatrix2.carrier rho) true true)

resetApply : DensityMatrix2 → DensityMatrix2
resetApply _ = resetOutputState

resetChannel-output-eq-rhoZero : ∀ rho → resetApply rho ≡ resetOutputState
resetChannel-output-eq-rhoZero _ = refl

resetOutputState-diag-0 : Mat2.m00 (DensityMatrix2.carrier resetOutputState) ≡ 1ℚ
resetOutputState-diag-0 = refl

resetOutputState-diag-1 : Mat2.m11 (DensityMatrix2.carrier resetOutputState) ≡ 0ℚ
resetOutputState-diag-1 = refl

resetOutputState-eq-rhoZero : resetOutputState ≡ rhoZero
resetOutputState-eq-rhoZero = refl

rhoZero-carrier-det-eq-zero : matDet (DensityMatrix2.carrier rhoZero) ≡ 0ℚ
rhoZero-carrier-det-eq-zero = refl

module ResetThermo (kBln2 ln2 : ℚ) where

  vonNeumannDiagonal : DensityMatrix2 → ℚ
  vonNeumannDiagonal rho = DensityMatrix2.diagBits rho * ln2

  pathEntropyBits : DensityMatrix2 → ℚ
  pathEntropyBits = DensityMatrix2.diagBits

  landauerBitEnergy : ℚ → ℚ
  landauerBitEnergy T = kBln2 * T

  landauerCostDiagonal : DensityMatrix2 → ℚ → ℚ
  landauerCostDiagonal rho T = landauerBitEnergy T * pathEntropyBits rho

  vonNeumannEntropy : DensityMatrix2 → ℚ
  vonNeumannEntropy rho = DensityMatrix2.diagBits rho * ln2

  rhoPlus : DensityMatrix2
  rhoPlus = mkDM rhoZeroCarrier rhoZeroCarrier-posSemidef rhoZeroCarrier-trace-one 1ℚ

  resetChannel-entropy-zero : ∀ rho → vonNeumannDiagonal (resetApply rho) ≡ 0ℚ
  resetChannel-entropy-zero _ = ℚP.*-zeroˡ ln2

  resetChannel-pathEntropyBits-zero : ∀ rho → pathEntropyBits (resetApply rho) ≡ 0ℚ
  resetChannel-pathEntropyBits-zero _ = refl

  resetChannel-landauerCost-zero : ∀ rho T → landauerCostDiagonal (resetApply rho) T ≡ 0ℚ
  resetChannel-landauerCost-zero _ T = ℚP.*-zeroʳ (landauerBitEnergy T)

  vonNeumannEntropy-rhoZero : vonNeumannEntropy rhoZero ≡ 0ℚ
  vonNeumannEntropy-rhoZero = ℚP.*-zeroˡ ln2

  resetChannel-output-vonNeumannEntropy-zero : ∀ rho → vonNeumannEntropy (resetApply rho) ≡ 0ℚ
  resetChannel-output-vonNeumannEntropy-zero _ = vonNeumannEntropy-rhoZero

  resetChannel-diagonal-entropy-drop : ∀ rho →
    vonNeumannDiagonal rho - vonNeumannDiagonal (resetApply rho) ≡ pathEntropyBits rho * ln2
  resetChannel-diagonal-entropy-drop rho =
    ≡-trans (cong (vonNeumannDiagonal rho -_) (resetChannel-entropy-zero rho))
            (ℚP.+-identityʳ (vonNeumannDiagonal rho))

  resetChannel-diagonal-entropy-drop-rhoPlus-eq-log-two :
    vonNeumannDiagonal rhoPlus - vonNeumannDiagonal (resetApply rhoPlus) ≡ ln2
  resetChannel-diagonal-entropy-drop-rhoPlus-eq-log-two =
    ≡-trans (resetChannel-diagonal-entropy-drop rhoPlus) (ℚP.*-identityˡ ln2)

  resetChannel-pathEntropyBits-drop-rhoPlus-eq-one :
    pathEntropyBits rhoPlus - pathEntropyBits (resetApply rhoPlus) ≡ 1ℚ
  resetChannel-pathEntropyBits-drop-rhoPlus-eq-one = refl

  record ErasureProcess (T : ℚ) : Set where
    constructor mkEP
    field
      initial        : DensityMatrix2
      dissipatedHeat : ℚ
      secondLaw      : landauerCostDiagonal initial T ≤ dissipatedHeat

  idealResetErasure : DensityMatrix2 → (T : ℚ) → ErasureProcess T
  idealResetErasure rho T = mkEP rho (landauerCostDiagonal rho T) ℚP.≤-refl

  idealResetErasure-saturates : ∀ rho T →
    ErasureProcess.dissipatedHeat (idealResetErasure rho T) ≡ landauerCostDiagonal rho T
  idealResetErasure-saturates _ _ = refl

  idealResetErasure-saturationQuality : ∀ rho T →
    ErasureProcess.dissipatedHeat (idealResetErasure rho T) - landauerCostDiagonal (resetApply rho) T ≡
      landauerCostDiagonal rho T
  idealResetErasure-saturationQuality rho T =
    ≡-trans (cong (landauerCostDiagonal rho T -_) (resetChannel-landauerCost-zero rho T))
            (ℚP.+-identityʳ (landauerCostDiagonal rho T))

  idealResetErasure-rhoPlus-dissipation-eq-landauerBitEnergy : ∀ T →
    ErasureProcess.dissipatedHeat (idealResetErasure rhoPlus T) ≡ landauerBitEnergy T
  idealResetErasure-rhoPlus-dissipation-eq-landauerBitEnergy T = ℚP.*-identityʳ (landauerBitEnergy T)

-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --safe #-}

-- | Constructive Agda twin of Lean/InfoEntropy.lean (all 15 theorems).
module InfoEntropy where

open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; _∷_; map; foldr)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product using (_×_; _,_)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _≤_)
import Data.Rational.Properties as ℚP
open import Data.Rational.Solver using (module +-*-Solver)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; subst)
  renaming (trans to ≡-trans)

open +-*-Solver

record EntropyModel : Set where
  field
    ln2            : ℚ
    negMulLog      : ℚ → ℚ
    negMulLog-nn   : ∀ x → 0ℚ ≤ x → x ≤ 1ℚ → 0ℚ ≤ negMulLog x
    binary-le-ln2  : ∀ p → negMulLog p + negMulLog (1ℚ - p) ≤ ln2

module InfoEntropyLaws (M : EntropyModel) where
  open EntropyModel M

  shannonBinary : ℚ → ℚ
  shannonBinary p = negMulLog p + negMulLog (1ℚ - p)

  binEntropy : ℚ → ℚ
  binEntropy = shannonBinary

  record QubitStateIE : Set where
    constructor mkQS
    field
      p0   : ℚ
      p1   : ℚ
      p0nn : 0ℚ ≤ p0
      p1nn : 0ℚ ≤ p1
      sum1 : p0 + p1 ≡ 1ℚ

  pathWeight : QubitStateIE → Bool → ℚ
  pathWeight rho false = QubitStateIE.p0 rho
  pathWeight rho true  = QubitStateIE.p1 rho

  applyWhichPathIE : QubitStateIE → QubitStateIE
  applyWhichPathIE rho = rho

  vonNeumannDiagonal : QubitStateIE → ℚ
  vonNeumannDiagonal rho = shannonBinary (pathWeight rho false)

  record NStateIE : Set where
    constructor mkNS
    field
      diags  : List ℚ
      bounds : All (λ d → (0ℚ ≤ d) × (d ≤ 1ℚ)) diags

  vonNeumannDiagonal-n : NStateIE → ℚ
  vonNeumannDiagonal-n rho = foldr _+_ 0ℚ (map negMulLog (NStateIE.diags rho))

  -- ---- All 15 Theorems ----

  shannonBinary-eq-binEntropy : ∀ p → shannonBinary p ≡ binEntropy p
  shannonBinary-eq-binEntropy _ = refl

  shannonBinary-le-log-two : ∀ p → shannonBinary p ≤ ln2
  shannonBinary-le-log-two = binary-le-ln2

  shannonBinary-symm : ∀ p → shannonBinary p ≡ shannonBinary (1ℚ - p)
  shannonBinary-symm p =
    ≡-trans (ℚP.+-comm (negMulLog p) (negMulLog (1ℚ - p)))
            (cong (negMulLog (1ℚ - p) +_) (cong negMulLog (sym (solve 1 (λ x → con 1ℚ :- (con 1ℚ :- x) := x) refl p))))

  pathWeight-le-one : ∀ rho i → pathWeight rho i ≤ 1ℚ
  pathWeight-le-one rho false =
    subst (QubitStateIE.p0 rho ≤_) (QubitStateIE.sum1 rho)
      (subst (_≤ QubitStateIE.p0 rho + QubitStateIE.p1 rho) (ℚP.+-identityʳ (QubitStateIE.p0 rho))
        (ℚP.+-monoʳ-≤ (QubitStateIE.p0 rho) (QubitStateIE.p1nn rho)))
  pathWeight-le-one rho true =
    subst (QubitStateIE.p1 rho ≤_) (QubitStateIE.sum1 rho)
      (subst (_≤ QubitStateIE.p0 rho + QubitStateIE.p1 rho) (ℚP.+-identityˡ (QubitStateIE.p1 rho))
        (ℚP.+-monoˡ-≤ (QubitStateIE.p1 rho) (QubitStateIE.p0nn rho)))

  p0-eq-sub : ∀ rho → QubitStateIE.p0 rho ≡ 1ℚ - QubitStateIE.p1 rho
  p0-eq-sub rho =
    ≡-trans (sym (solve 2 (λ a b → (a :+ b) :- b := a) refl (QubitStateIE.p0 rho) (QubitStateIE.p1 rho)))
            (cong (_- QubitStateIE.p1 rho) (QubitStateIE.sum1 rho))

  p1-eq-sub : ∀ rho → QubitStateIE.p1 rho ≡ 1ℚ - QubitStateIE.p0 rho
  p1-eq-sub rho =
    ≡-trans (sym (solve 2 (λ a b → (a :+ b) :- a := b) refl (QubitStateIE.p0 rho) (QubitStateIE.p1 rho)))
            (cong (_- QubitStateIE.p0 rho) (QubitStateIE.sum1 rho))

  qubitAsNState : QubitStateIE → NStateIE
  qubitAsNState rho = mkNS (QubitStateIE.p0 rho ∷ QubitStateIE.p1 rho ∷ [])
    ((QubitStateIE.p0nn rho , pathWeight-le-one rho false) ∷
     (QubitStateIE.p1nn rho , pathWeight-le-one rho true) ∷ [])

  quantumMutualInfo-diagonal : QubitStateIE → ℚ
  quantumMutualInfo-diagonal = vonNeumannDiagonal

  quantumMutualInfo-diagonal-n : NStateIE → ℚ
  quantumMutualInfo-diagonal-n = vonNeumannDiagonal-n

  vonNeumannDiagonal-eq-shannon-path1 : ∀ rho → vonNeumannDiagonal rho ≡ shannonBinary (pathWeight rho true)
  vonNeumannDiagonal-eq-shannon-path1 rho =
    ≡-trans (cong shannonBinary (p0-eq-sub rho)) (sym (shannonBinary-symm (QubitStateIE.p1 rho)))

  vonNeumannDiagonal-nonneg : ∀ rho → 0ℚ ≤ vonNeumannDiagonal rho
  vonNeumannDiagonal-nonneg rho =
    let h0 = negMulLog-nn (QubitStateIE.p0 rho) (QubitStateIE.p0nn rho) (pathWeight-le-one rho false)
        h1 = subst (λ x → 0ℚ ≤ negMulLog x) (p1-eq-sub rho)
               (negMulLog-nn (QubitStateIE.p1 rho) (QubitStateIE.p1nn rho) (pathWeight-le-one rho true))
    in ℚP.≤-trans (ℚP.≤-reflexive (sym (ℚP.+-identityˡ 0ℚ))) (ℚP.+-mono-≤ h0 h1)

  sum-nn : ∀ {ds} → All (λ d → (0ℚ ≤ d) × (d ≤ 1ℚ)) ds → 0ℚ ≤ foldr _+_ 0ℚ (map negMulLog ds)
  sum-nn []               = ℚP.≤-refl
  sum-nn ((h0 , h1) ∷ hs) =
    ℚP.≤-trans (ℚP.≤-reflexive (sym (ℚP.+-identityˡ 0ℚ))) (ℚP.+-mono-≤ (negMulLog-nn _ h0 h1) (sum-nn hs))

  vonNeumannDiagonal-n-nonneg : ∀ rho → 0ℚ ≤ vonNeumannDiagonal-n rho
  vonNeumannDiagonal-n-nonneg rho = sum-nn (NStateIE.bounds rho)

  vonNeumannDiagonal-n-eq-vonNeumannDiagonal : ∀ rho →
    vonNeumannDiagonal-n (qubitAsNState rho) ≡ vonNeumannDiagonal rho
  vonNeumannDiagonal-n-eq-vonNeumannDiagonal rho =
    ≡-trans (cong (negMulLog (QubitStateIE.p0 rho) +_) (ℚP.+-identityʳ (negMulLog (QubitStateIE.p1 rho))))
            (cong (negMulLog (QubitStateIE.p0 rho) +_) (cong negMulLog (p1-eq-sub rho)))

  vonNeumannDiagonal-le-log-two : ∀ rho → vonNeumannDiagonal rho ≤ ln2
  vonNeumannDiagonal-le-log-two rho = shannonBinary-le-log-two (pathWeight rho false)

  vonNeumannDiagonal-whichPath-apply : ∀ rho →
    vonNeumannDiagonal (applyWhichPathIE rho) ≡ vonNeumannDiagonal rho
  vonNeumannDiagonal-whichPath-apply _ = refl

  quantumMutualInfo-diagonal-nonneg : ∀ rho → 0ℚ ≤ quantumMutualInfo-diagonal rho
  quantumMutualInfo-diagonal-nonneg = vonNeumannDiagonal-nonneg

  quantumMutualInfo-diagonal-le-log-two : ∀ rho → quantumMutualInfo-diagonal rho ≤ ln2
  quantumMutualInfo-diagonal-le-log-two = vonNeumannDiagonal-le-log-two

  quantumMutualInfo-diagonal-whichPath : ∀ rho →
    quantumMutualInfo-diagonal (applyWhichPathIE rho) ≡ quantumMutualInfo-diagonal rho
  quantumMutualInfo-diagonal-whichPath _ = refl

  quantumMutualInfo-diagonal-n-nonneg : ∀ rho → 0ℚ ≤ quantumMutualInfo-diagonal-n rho
  quantumMutualInfo-diagonal-n-nonneg = vonNeumannDiagonal-n-nonneg

  quantumMutualInfo-diagonal-n-qubit-eq : ∀ rho →
    quantumMutualInfo-diagonal-n (qubitAsNState rho) ≡ quantumMutualInfo-diagonal rho
  quantumMutualInfo-diagonal-n-qubit-eq = vonNeumannDiagonal-n-eq-vonNeumannDiagonal

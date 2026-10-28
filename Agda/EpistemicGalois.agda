-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
-- Twin of Lean/EpistemicGalois.lean: for a positive bit energy b the energy an information requirement needs
-- (requiredEnergy, I times b) and the information an energy budget buys (acquirableInfo, E over b) form a Galois
-- connection, each map is monotone, and the two are inverse. Lean takes b to be the Landauer bit energy k_B T ln 2 at
-- a positive temperature; over the exact rationals of Agda/KnowingFibreLaw.agda the logarithm is the record PathLog,
-- which proves ln 2 non-negative, so the bit energy's positivity is the instance argument here. A path probe fits an
-- energy budget exactly when its information, in nats at the bit energy kT (the measurement cost of
-- KnowingFibreLaw, kT times the information in nats, which is the cost in bits at k_B T ln 2), fits the acquirable
-- bound. No postulate.

module EpistemicGalois where

open import Data.Product using (_×_; _,_)
open import Data.Rational using (ℚ; _*_; _≤_; 1/_; Positive; NonZero)
open import Data.Rational.Properties
  using (pos⇒nonZero; pos⇒nonNeg; 1/pos⇒pos; *-assoc; *-comm; *-inverseˡ; *-inverseʳ; *-identityʳ; *-cancelʳ-≤-pos;
         *-monoʳ-≤-nonNeg)
open import Function using (_⇔_; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open import DensityStateSpec using (DensityMatrix2)
open import KnowingFibreLaw using (PathLog; PathProbe; EpistemicMI; measurementCost)

-- The energy I units of information need at bit energy b (the left adjoint).
requiredEnergy : ℚ → ℚ → ℚ
requiredEnergy b I = I * b

-- The information an energy budget E buys at a positive bit energy b (the right adjoint).
acquirableInfo : (b : ℚ) → .{{Positive b}} → ℚ → ℚ
acquirableInfo b E = E * (1/ b) {{pos⇒nonZero b}}

module _ (b : ℚ) {{pb : Positive b}} where
  private
    instance
      nzb : NonZero b
      nzb = pos⇒nonZero b
      nnb = pos⇒nonNeg b
      pinv : Positive (1/ b)
      pinv = 1/pos⇒pos b
      nninv = pos⇒nonNeg (1/ b)

    -- (E / b) b = E and (I b) / b = I.
    divMul : ∀ E → acquirableInfo b E * b ≡ E
    divMul E = trans (*-assoc E (1/ b) b) (trans (cong (E *_) (*-inverseˡ b)) (*-identityʳ E))

    mulDiv : ∀ I → requiredEnergy b I * (1/ b) ≡ I
    mulDiv I = trans (*-assoc I b (1/ b)) (trans (cong (I *_) (*-inverseʳ b)) (*-identityʳ I))

  requiredEnergy-mono : ∀ {I₁ I₂} → I₁ ≤ I₂ → requiredEnergy b I₁ ≤ requiredEnergy b I₂
  requiredEnergy-mono = *-monoʳ-≤-nonNeg b

  acquirableInfo-mono : ∀ {E₁ E₂} → E₁ ≤ E₂ → acquirableInfo b E₁ ≤ acquirableInfo b E₂
  acquirableInfo-mono = *-monoʳ-≤-nonNeg (1/ b)

  landauer-galois-connection : ∀ I E → (requiredEnergy b I ≤ E) ⇔ (I ≤ acquirableInfo b E)
  landauer-galois-connection I E = mk⇔
    (λ h → *-cancelʳ-≤-pos b (subst (requiredEnergy b I ≤_) (sym (divMul E)) h))
    (λ h → subst (requiredEnergy b I ≤_) (divMul E) (*-monoʳ-≤-nonNeg b h))

  requiredEnergy-acquirableInfo : ∀ E → requiredEnergy b (acquirableInfo b E) ≡ E
  requiredEnergy-acquirableInfo = divMul

  acquirableInfo-requiredEnergy : ∀ I → acquirableInfo b (requiredEnergy b I) ≡ I
  acquirableInfo-requiredEnergy = mulDiv

-- A path probe fits an energy budget exactly when its information in nats fits the acquirable bound at kT.
probe-budget-iff-info-bound : (L : PathLog) (p : PathProbe) (ρ : DensityMatrix2) (kT : ℚ) {{_ : Positive kT}} (E : ℚ) →
  (measurementCost L p ρ kT ≤ E) ⇔ (EpistemicMI L p ρ ≤ acquirableInfo kT E)
probe-budget-iff-info-bound L p ρ kT E =
  subst (λ c → (c ≤ E) ⇔ (EpistemicMI L p ρ ≤ acquirableInfo kT E)) (*-comm (EpistemicMI L p ρ) kT)
    (landauer-galois-connection kT (EpistemicMI L p ρ) E)

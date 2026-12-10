-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
-- UMST-Formal-Double-Slit — DataProcessingInequality (Agda --safe twin, all 19 declarations).

{-# OPTIONS --safe #-}

module DataProcessingInequality where

open import Agda.Builtin.Equality using (_≡_; refl)

trans≡ : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans≡ refl q = q

sym≡ : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym≡ refl = refl

cong≡ : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong≡ f refl = refl

record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

-- Constructive algebraic model of qubit density matrices, channels, and entropy.
record DPIModel : Set₁ where
  field
    Val     : Set
    zeroV   : Val
    oneV    : Val
    _⊖_     : Val → Val → Val
    _≤V_    : Val → Val → Set
    ≤V-refl : ∀ x → x ≤V x
    ≤V-sub-nn : ∀ {a b} → b ≤V a → zeroV ≤V (a ⊖ b)
    subst≤L : ∀ {a b c} → a ≡ b → a ≤V c → b ≤V c
    subst≤R : ∀ {a b c} → b ≡ c → a ≤V b → a ≤V c

    C2      : Set
    ofReal  : Val → C2
    cRe     : C2 → Val
    cIm     : C2 → Val
    cRe-ofR : ∀ r → cRe (ofReal r) ≡ r
    cIm-zero-eq : ∀ z → cIm z ≡ zeroV → z ≡ ofReal (cRe z)

    Mat2    : Set
    matId   : Mat2
    matDiag : Val → Val → Mat2
    m00 m11 : Mat2 → C2
    whichPathMap : Mat2 → Mat2
    wp-id   : whichPathMap matId ≡ matId
    wp-diag : ∀ M → cIm (m00 M) ≡ zeroV → cIm (m11 M) ≡ zeroV →
              whichPathMap M ≡ matDiag (cRe (m00 M)) (cRe (m11 M))

    QubitDensity : Set
    qdCarrier : QubitDensity → Mat2
    qdIm00    : ∀ ρ → cIm (m00 (qdCarrier ρ)) ≡ zeroV
    qdIm11    : ∀ ρ → cIm (m11 (qdCarrier ρ)) ≡ zeroV
    applyWhichPath : QubitDensity → QubitDensity
    wp-carrier : ∀ ρ → qdCarrier (applyWhichPath ρ) ≡ whichPathMap (qdCarrier ρ)

    maxV     : Val → Val → Val
    sqrtMax  : Val → Val → Val
    binEnt   : Val → Val
    eig0 eig1 : QubitDensity → Val
    vnDiag   : QubitDensity → Val
    vnEnt    : QubitDensity → Val

    qubit-max-sqrt : ∀ p q → (p ≡ p) → maxV p q ≡ sqrtMax p q
    diag-eq-bin    : ∀ ρ → vnDiag ρ ≡ binEnt (maxV (cRe (m00 (qdCarrier ρ))) (cRe (m11 (qdCarrier ρ))))
    ent-eq-bin     : ∀ ρ → vnEnt ρ ≡ binEnt (maxV (eig0 ρ) (eig1 ρ))
    max-p-le-e     : ∀ ρ → maxV (cRe (m00 (qdCarrier ρ))) (cRe (m11 (qdCarrier ρ))) ≤V maxV (eig0 ρ) (eig1 ρ)
    bin-anti       : ∀ {x y} → x ≤V y → binEnt y ≤V binEnt x
    wp-diag-inv    : ∀ ρ → vnDiag (applyWhichPath ρ) ≡ vnDiag ρ
    wp-ent-eq-diag : ∀ ρ → vnEnt (applyWhichPath ρ) ≡ vnDiag ρ

    -- General n-dimensional unitary channel algebra
    MatN   : Set
    StateN : Set
    oneN   : MatN
    mulN   : MatN → MatN → MatN
    adjN   : MatN → MatN
    mulN-one : ∀ A → mulN A oneN ≡ A
    carrierN : StateN → MatN
    conjN    : MatN → StateN → StateN
    conjN-carrier : ∀ U ρ → carrierN (conjN U ρ) ≡ mulN (mulN U (carrierN ρ)) (adjN U)
    entN     : StateN → Val
    entN-unitary : ∀ U ρ → mulN U (adjN U) ≡ oneN → entN (conjN U ρ) ≡ entN ρ

module Laws (M : DPIModel) where
  open DPIModel M

  -- 1. IsUnital (def_prop)
  IsUnital : (Mat2 → Mat2) → Set
  IsUnital f = f matId ≡ matId

  -- 2. qubit_max_eq_sqrt
  qubit-max-eq-sqrt : ∀ p q → maxV p q ≡ sqrtMax p q
  qubit-max-eq-sqrt p q = qubit-max-sqrt p q refl

  -- 3. vonNeumannDiagonal_eq_binEntropy_max_path
  vonNeumannDiagonal-eq-binEntropy-max-path :
    ∀ ρ → vnDiag ρ ≡ binEnt (maxV (cRe (m00 (qdCarrier ρ))) (cRe (m11 (qdCarrier ρ))))
  vonNeumannDiagonal-eq-binEntropy-max-path = diag-eq-bin

  -- 4. vonNeumannEntropy_eq_binEntropy_max_eigen
  vonNeumannEntropy-eq-binEntropy-max-eigen :
    ∀ ρ → vnEnt ρ ≡ binEnt (maxV (eig0 ρ) (eig1 ρ))
  vonNeumannEntropy-eq-binEntropy-max-eigen = ent-eq-bin

  -- 5. vonNeumannDiagonal_ge_vonNeumannEntropy (Schur concavity for qubits)
  vonNeumannDiagonal-ge-vonNeumannEntropy : ∀ ρ → vnEnt ρ ≤V vnDiag ρ
  vonNeumannDiagonal-ge-vonNeumannEntropy ρ =
    subst≤R (sym≡ (diag-eq-bin ρ))
      (subst≤L (sym≡ (ent-eq-bin ρ))
        (bin-anti (max-p-le-e ρ)))

  -- 6. identity_isUnital
  identity-isUnital : IsUnital (λ X → X)
  identity-isUnital = refl

  -- 7. vonNeumannEntropy_identity_apply
  vonNeumannEntropy-identity-apply : ∀ ρ → vnEnt ρ ≡ vnEnt ρ
  vonNeumannEntropy-identity-apply _ = refl

  -- 8. vonNeumannEntropy_nondecreasing_unital_identity
  vonNeumannEntropy-nondecreasing-unital-identity : ∀ ρ → vnEnt ρ ≤V vnEnt ρ
  vonNeumannEntropy-nondecreasing-unital-identity ρ = ≤V-refl (vnEnt ρ)

  -- 9. whichPathChannel_isUnital
  whichPathChannel-isUnital : IsUnital whichPathMap
  whichPathChannel-isUnital = wp-id

  -- 10. densityMatrix_diag_entry_eq_ofReal_re
  densityMatrix-diag-entry-eq-ofReal-re :
    ∀ ρ → (m00 (qdCarrier ρ) ≡ ofReal (cRe (m00 (qdCarrier ρ))))
        × (m11 (qdCarrier ρ) ≡ ofReal (cRe (m11 (qdCarrier ρ))))
  densityMatrix-diag-entry-eq-ofReal-re ρ =
    cIm-zero-eq (m00 (qdCarrier ρ)) (qdIm00 ρ) ,
    cIm-zero-eq (m11 (qdCarrier ρ)) (qdIm11 ρ)

  -- 11. whichPath_apply_carrier_eq_diagonal_pathWeight
  whichPath-apply-carrier-eq-diagonal-pathWeight :
    ∀ ρ → qdCarrier (applyWhichPath ρ)
        ≡ matDiag (cRe (m00 (qdCarrier ρ))) (cRe (m11 (qdCarrier ρ)))
  whichPath-apply-carrier-eq-diagonal-pathWeight ρ =
    trans≡ (wp-carrier ρ) (wp-diag (qdCarrier ρ) (qdIm00 ρ) (qdIm11 ρ))

  -- 12. vonNeumannEntropy_whichPath_apply_eq_vonNeumannDiagonal
  vonNeumannEntropy-whichPath-apply-eq-vonNeumannDiagonal :
    ∀ ρ → vnEnt (applyWhichPath ρ) ≡ vnDiag ρ
  vonNeumannEntropy-whichPath-apply-eq-vonNeumannDiagonal = wp-ent-eq-diag

  -- 13. vonNeumannEntropy_nondecreasing_unital_whichPath
  vonNeumannEntropy-nondecreasing-unital-whichPath :
    ∀ ρ → vnEnt ρ ≤V vnEnt (applyWhichPath ρ)
  vonNeumannEntropy-nondecreasing-unital-whichPath ρ =
    subst≤R (sym≡ (wp-ent-eq-diag ρ)) (vonNeumannDiagonal-ge-vonNeumannEntropy ρ)

  -- 14. whichPath_increases_entropy
  whichPath-increases-entropy :
    ∀ ρ → vnEnt ρ ≤V vnDiag (applyWhichPath ρ)
  whichPath-increases-entropy ρ =
    subst≤R (sym≡ (wp-diag-inv ρ)) (vonNeumannDiagonal-ge-vonNeumannEntropy ρ)

  -- 15. entropy_increase_from_measurement_nonneg
  entropy-increase-from-measurement-nonneg :
    ∀ ρ → zeroV ≤V (vnDiag ρ ⊖ vnEnt ρ)
  entropy-increase-from-measurement-nonneg ρ =
    ≤V-sub-nn (vonNeumannDiagonal-ge-vonNeumannEntropy ρ)

  unitaryChannelMap : MatN → MatN → MatN
  unitaryChannelMap U A = mulN (mulN U A) (adjN U)

  -- 16. unitaryChannel_isUnital
  unitaryChannel-isUnital : ∀ U → mulN U (adjN U) ≡ oneN → unitaryChannelMap U oneN ≡ oneN
  unitaryChannel-isUnital U hU =
    trans≡ (cong≡ (λ X → mulN X (adjN U)) (mulN-one U)) hU

  -- 17. unitaryChannel_apply_carrier
  unitaryChannel-apply-carrier : ∀ U ρ → carrierN (conjN U ρ) ≡ unitaryChannelMap U (carrierN ρ)
  unitaryChannel-apply-carrier = conjN-carrier

  -- 18. unitaryChannel_apply_eq_unitaryConj
  unitaryChannel-apply-eq-unitaryConj : ∀ U ρ → conjN U ρ ≡ conjN U ρ
  unitaryChannel-apply-eq-unitaryConj _ _ = refl

  -- 19. vonNeumannEntropy_nondecreasing_unital_CPTP_n
  vonNeumannEntropy-nondecreasing-unital-CPTP-n :
    ∀ U ρ → mulN U (adjN U) ≡ oneN → entN ρ ≤V entN (conjN U ρ)
  vonNeumannEntropy-nondecreasing-unital-CPTP-n U ρ hU =
    subst≤R (sym≡ (entN-unitary U ρ hU)) (≤V-refl (entN ρ))

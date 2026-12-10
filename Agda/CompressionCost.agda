-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
-- UMST-Formal-Double-Slit — CompressionCost (Agda --safe twin).

{-# OPTIONS --safe #-}

module CompressionCost where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)

trans≡ : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans≡ refl q = q

sym≡ : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym≡ refl = refl

cong≡ : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong≡ f refl = refl

pow2 : Nat → Nat
pow2 zero    = 1
pow2 (suc b) = 2 * pow2 b

data _≤ℕ_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ℕ n
  s≤s : ∀ {m n} → m ≤ℕ n → suc m ≤ℕ suc n

-- Parameterized ordered-ring + natural-logarithm algebra (constructive, zero postulates).
record CompressionModel : Set₁ where
  field
    Val        : Set
    zeroV      : Val
    _⊕_        : Val → Val → Val
    _⊖_        : Val → Val → Val
    _⊗_        : Val → Val → Val
    _≤V_       : Val → Val → Set
    ofNat      : Nat → Val
    lnN        : Nat → Val
    shannonUni : Nat → Val
    diracEnt   : Val
    floorLog2  : Nat → Nat

    -- Algebraic & thermodynamic laws
    ≤V-trans     : ∀ {a b c} → a ≤V b → b ≤V c → a ≤V c
    ≤V-subst-l   : ∀ {a b c} → a ≡ b → a ≤V c → b ≤V c
    sub-zero     : ∀ x → (x ⊖ zeroV) ≡ x
    dirac-is-0   : diracEnt ≡ zeroV
    shannon-uni  : ∀ N → 1 ≤ℕ N → shannonUni N ≡ lnN N
    ln-one       : lnN 1 ≡ zeroV
    ln-mul       : ∀ a b → 1 ≤ℕ a → 1 ≤ℕ b → lnN (a * b) ≡ (lnN a ⊕ lnN b)
    ln-mono      : ∀ {a b} → 1 ≤ℕ a → a ≤ℕ b → lnN a ≤V lnN b
    ofNat-zero   : ofNat 0 ≡ zeroV
    ofNat-suc    : ∀ n → ofNat (suc n) ≡ (ofNat n ⊕ ofNat 1)
    mul-zero-l   : ∀ x → (zeroV ⊗ x) ≡ zeroV
    mul-one-l    : ∀ x → (ofNat 1 ⊗ x) ≡ x
    mul-add-r    : ∀ a b c → ((a ⊕ b) ⊗ c) ≡ ((a ⊗ c) ⊕ (b ⊗ c))
    add-comm     : ∀ a b → (a ⊕ b) ≡ (b ⊕ a)
    mul-assoc    : ∀ a b c → ((a ⊗ b) ⊗ c) ≡ (a ⊗ (b ⊗ c))
    mul-comm     : ∀ a b → (a ⊗ b) ≡ (b ⊗ a)
    mul-mono-l   : ∀ {k a b} → zeroV ≤V k → a ≤V b → (k ⊗ a) ≤V (k ⊗ b)
    log2-pow-le  : ∀ N → 1 ≤ℕ N → pow2 (floorLog2 N) ≤ℕ N
    log2-pow2    : ∀ b → floorLog2 (pow2 b) ≡ b

    -- Second law in SI form: deltaS <= W / (kB * T) yields kB * T * deltaS <= W
    eraseSecondLawSI : Val → Val → Val → Val → Set
    secondLaw-mul    : ∀ {kB T dS W} → eraseSecondLawSI kB T dS W → ((kB ⊗ T) ⊗ dS) ≤V W

module Laws (M : CompressionModel) where
  open CompressionModel M

  pow2-ge-1 : ∀ b → 1 ≤ℕ pow2 b
  pow2-ge-1 zero = s≤s z≤n
  pow2-ge-1 (suc b) with pow2 b | pow2-ge-1 b
  ... | suc k | _ = s≤s z≤n

  ln-pow2 : ∀ b → lnN (pow2 b) ≡ (ofNat b ⊗ lnN 2)
  ln-pow2 zero =
    trans≡ ln-one (sym≡ (trans≡ (cong≡ (_⊗ lnN 2) ofNat-zero) (mul-zero-l (lnN 2))))
  ln-pow2 (suc b) =
    trans≡
      (ln-mul 2 (pow2 b) (s≤s z≤n) (pow2-ge-1 b))
      (trans≡
        (cong≡ (lnN 2 ⊕_) (ln-pow2 b))
        (trans≡
          (add-comm (lnN 2) (ofNat b ⊗ lnN 2))
          (trans≡
            (cong≡ ((ofNat b ⊗ lnN 2) ⊕_) (sym≡ (mul-one-l (lnN 2))))
            (trans≡
              (sym≡ (mul-add-r (ofNat b) (ofNat 1) (lnN 2)))
              (cong≡ (_⊗ lnN 2) (sym≡ (ofNat-suc b)))))))

  -- 1. Uniform distribution on N states has Shannon entropy ln N.
  shannonEntropy-uniform : ∀ N → 1 ≤ℕ N → shannonUni N ≡ lnN N
  shannonEntropy-uniform = shannon-uni

  -- 2. Compressing N equally likely states to one lowers entropy by ln N.
  compressionEntropyDrop : ∀ N → 1 ≤ℕ N → (shannonUni N ⊖ diracEnt) ≡ lnN N
  compressionEntropyDrop N hN =
    trans≡
      (cong≡ (shannonUni N ⊖_) dirac-is-0)
      (trans≡ (sub-zero (shannonUni N)) (shannon-uni N hN))

  -- 3. Compression bound in SI form: k_B T ln N <= W.
  compressionBoundSI : ∀ {N kB T W} → eraseSecondLawSI kB T (lnN N) W → ((kB ⊗ T) ⊗ lnN N) ≤V W
  compressionBoundSI h = secondLaw-mul h

  -- 4. Whole bits destroyed never exceed entropy: floor(log2 N) * ln 2 <= ln N.
  floorBits-le-entropy : ∀ N → 1 ≤ℕ N → (ofNat (floorLog2 N) ⊗ lnN 2) ≤V lnN N
  floorBits-le-entropy N hN =
    ≤V-subst-l (ln-pow2 (floorLog2 N))
      (ln-mono (pow2-ge-1 (floorLog2 N)) (log2-pow-le N hN))

  -- 5. Landauer cost of whole bits destroyed is a lower bound on compression work.
  floorBitsCost-le-work :
    ∀ {N kB T W} → 1 ≤ℕ N → zeroV ≤V (kB ⊗ T) →
    eraseSecondLawSI kB T (lnN N) W →
    (ofNat (floorLog2 N) ⊗ ((kB ⊗ T) ⊗ lnN 2)) ≤V W
  floorBitsCost-le-work {N} {kB} {T} {W} hN hkT h =
    let step1 = mul-mono-l hkT (floorBits-le-entropy N hN)
        step2 = ≤V-trans step1 (compressionBoundSI h)
        assoc-eq : ((kB ⊗ T) ⊗ (ofNat (floorLog2 N) ⊗ lnN 2))
                 ≡ (ofNat (floorLog2 N) ⊗ ((kB ⊗ T) ⊗ lnN 2))
        assoc-eq =
          trans≡ (sym≡ (mul-assoc (kB ⊗ T) (ofNat (floorLog2 N)) (lnN 2)))
            (trans≡ (cong≡ (_⊗ lnN 2) (mul-comm (kB ⊗ T) (ofNat (floorLog2 N))))
              (mul-assoc (ofNat (floorLog2 N)) (kB ⊗ T) (lnN 2)))
    in ≤V-subst-l assoc-eq step2

  -- 6. For a power of two the floor is exact: floor(log2 (2^b)) * ln 2 = ln (2^b).
  floorBits-pow-two : ∀ b → (ofNat (floorLog2 (pow2 b)) ⊗ lnN 2) ≡ lnN (pow2 b)
  floorBits-pow-two b =
    trans≡ (cong≡ (λ k → ofNat k ⊗ lnN 2) (log2-pow2 b)) (sym≡ (ln-pow2 b))

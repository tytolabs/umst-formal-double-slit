-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --safe #-}

-- | Constructive Agda twin of Lean/MeasurementChannel.lean (all 16 theorems).
module MeasurementChannel where

open import Data.Bool using (Bool; true; false; if_then_else_; _∧_; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; map; foldr)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _≤_)
import Data.Rational.Properties as ℚP
open import Data.Rational.Solver using (module +-*-Solver)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; subst)
  renaming (trans to ≡-trans)

open +-*-Solver

eqB : Bool → Bool → Bool
eqB false false = true
eqB true  true  = true
eqB _     _     = false

record Mat2 : Set where
  constructor mkM
  field
    m00 m01 m10 m11 : ℚ

mkM-ext : ∀ {a b c d a' b' c' d'} → a ≡ a' → b ≡ b' → c ≡ c' → d ≡ d' → mkM a b c d ≡ mkM a' b' c' d'
mkM-ext refl refl refl refl = refl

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

matZero : Mat2
matZero = mkM 0ℚ 0ℚ 0ℚ 0ℚ

matEye : Mat2
matEye = mkM 1ℚ 0ℚ 0ℚ 1ℚ

matTrace : Mat2 → ℚ
matTrace A = Mat2.m00 A + Mat2.m11 A

matDiag : ℚ → ℚ → Mat2
matDiag d0 d1 = mkM d0 0ℚ 0ℚ d1

matEntry : Mat2 → Bool → Bool → ℚ
matEntry A false false = Mat2.m00 A
matEntry A false true  = Mat2.m01 A
matEntry A true  false = Mat2.m10 A
matEntry A true  true  = Mat2.m11 A

PosSemidef2 : Mat2 → Set
PosSemidef2 A = ∀ x y → 0ℚ ≤ x * (Mat2.m00 A * x + Mat2.m01 A * y) + y * (Mat2.m10 A * x + Mat2.m11 A * y)

matSum : List Mat2 → Mat2
matSum []       = matZero
matSum (A ∷ xs) = matAdd A (matSum xs)

matTrace-add : ∀ A B → matTrace (matAdd A B) ≡ matTrace A + matTrace B
matTrace-add A B =
  solve 4 (λ a b c d → (a :+ b) :+ (c :+ d) := (a :+ c) :+ (b :+ d))
        refl (Mat2.m00 A) (Mat2.m00 B) (Mat2.m11 A) (Mat2.m11 B)

matTrace-mul-cycle : ∀ K rho →
  matTrace (matMul (matMul K rho) (matT K)) ≡ matTrace (matMul rho (matMul (matT K) K))
matTrace-mul-cycle (mkM k00 k01 k10 k11) (mkM r00 r01 r10 r11) =
  solve 8 (λ a b c d e f g h →
    ((a :* e :+ b :* g) :* a :+ (a :* f :+ b :* h) :* b) :+
    ((c :* e :+ d :* g) :* c :+ (c :* f :+ d :* h) :* d) :=
    (e :* (a :* a :+ c :* c) :+ f :* (b :* a :+ d :* c)) :+
    (g :* (a :* b :+ c :* d) :+ h :* (b :* b :+ d :* d)))
    refl k00 k01 k10 k11 r00 r01 r10 r11

matMul-add-r : ∀ A B C → matMul A (matAdd B C) ≡ matAdd (matMul A B) (matMul A C)
matMul-add-r (mkM a00 a01 a10 a11) (mkM b00 b01 b10 b11) (mkM c00 c01 c10 c11) =
  mkM-ext
    (solve 6 (λ a b x y u v → a :* (x :+ u) :+ b :* (y :+ v) := (a :* x :+ b :* y) :+ (a :* u :+ b :* v)) refl a00 a01 b00 b10 c00 c10)
    (solve 6 (λ a b x y u v → a :* (x :+ u) :+ b :* (y :+ v) := (a :* x :+ b :* y) :+ (a :* u :+ b :* v)) refl a00 a01 b01 b11 c01 c11)
    (solve 6 (λ a b x y u v → a :* (x :+ u) :+ b :* (y :+ v) := (a :* x :+ b :* y) :+ (a :* u :+ b :* v)) refl a10 a11 b00 b10 c00 c10)
    (solve 6 (λ a b x y u v → a :* (x :+ u) :+ b :* (y :+ v) := (a :* x :+ b :* y) :+ (a :* u :+ b :* v)) refl a10 a11 b01 b11 c01 c11)

matMul-zero-r : ∀ A → matMul A matZero ≡ matZero
matMul-zero-r (mkM a00 a01 a10 a11) =
  mkM-ext
    (solve 2 (λ a b → a :* con 0ℚ :+ b :* con 0ℚ := con 0ℚ) refl a00 a01)
    (solve 2 (λ a b → a :* con 0ℚ :+ b :* con 0ℚ := con 0ℚ) refl a00 a01)
    (solve 2 (λ a b → a :* con 0ℚ :+ b :* con 0ℚ := con 0ℚ) refl a10 a11)
    (solve 2 (λ a b → a :* con 0ℚ :+ b :* con 0ℚ := con 0ℚ) refl a10 a11)

matMul-one-r : ∀ A → matMul A matEye ≡ A
matMul-one-r (mkM a00 a01 a10 a11) =
  mkM-ext
    (solve 2 (λ a b → a :* con 1ℚ :+ b :* con 0ℚ := a) refl a00 a01)
    (solve 2 (λ a b → a :* con 0ℚ :+ b :* con 1ℚ := b) refl a00 a01)
    (solve 2 (λ a b → a :* con 1ℚ :+ b :* con 0ℚ := a) refl a10 a11)
    (solve 2 (λ a b → a :* con 0ℚ :+ b :* con 1ℚ := b) refl a10 a11)

matMul-one-l : ∀ A → matMul matEye A ≡ A
matMul-one-l (mkM a00 a01 a10 a11) =
  mkM-ext
    (solve 2 (λ a b → con 1ℚ :* a :+ con 0ℚ :* b := a) refl a00 a10)
    (solve 2 (λ a b → con 1ℚ :* a :+ con 0ℚ :* b := a) refl a01 a11)
    (solve 2 (λ a b → con 0ℚ :* a :+ con 1ℚ :* b := b) refl a00 a10)
    (solve 2 (λ a b → con 0ℚ :* a :+ con 1ℚ :* b := b) refl a01 a11)

matAdd-zero-r : ∀ A → matAdd A matZero ≡ A
matAdd-zero-r (mkM a00 a01 a10 a11) =
  mkM-ext (ℚP.+-identityʳ a00) (ℚP.+-identityʳ a01) (ℚP.+-identityʳ a10) (ℚP.+-identityʳ a11)

record KrausChannel : Set where
  constructor mkKC
  field
    ops : List Mat2
    tp  : matSum (map (λ K → matMul (matT K) K) ops) ≡ matEye

krausMap : KrausChannel → Mat2 → Mat2
krausMap κ rho = matSum (map (λ K → matMul (matMul K rho) (matT K)) (KrausChannel.ops κ))

-- ---- Theorems 1-8 ----

map-expand : ∀ κ rho →
  krausMap κ rho ≡ matSum (map (λ K → matMul (matMul K rho) (matT K)) (KrausChannel.ops κ))
map-expand _ _ = refl

posSemidef-map-term : ∀ K rho → PosSemidef2 rho → PosSemidef2 (matMul (matMul K rho) (matT K))
posSemidef-map-term (mkM k00 k01 k10 k11) (mkM r00 r01 r10 r11) hrho x y =
  let u = k00 * x + k10 * y
      v = k01 * x + k11 * y
      eq = solve 10 (λ a b c d e f g h x y →
        (a :* x :+ c :* y) :* (e :* (a :* x :+ c :* y) :+ f :* (b :* x :+ d :* y)) :+
        (b :* x :+ d :* y) :* (g :* (a :* x :+ c :* y) :+ h :* (b :* x :+ d :* y)) :=
        x :* (((a :* e :+ b :* g) :* a :+ (a :* f :+ b :* h) :* b) :* x :+
              ((a :* e :+ b :* g) :* c :+ (a :* f :+ b :* h) :* d) :* y) :+
        y :* (((c :* e :+ d :* g) :* a :+ (c :* f :+ d :* h) :* b) :* x :+
              ((c :* e :+ d :* g) :* c :+ (c :* f :+ d :* h) :* d) :* y))
        refl k00 k01 k10 k11 r00 r01 r10 r11 x y
  in subst (0ℚ ≤_) eq (hrho u v)

posSemidef-zero : PosSemidef2 matZero
posSemidef-zero x y =
  subst (0ℚ ≤_) (sym (solve 2 (λ x y → x :* (con 0ℚ :* x :+ con 0ℚ :* y) :+ y :* (con 0ℚ :* x :+ con 0ℚ :* y) := con 0ℚ) refl x y)) ℚP.≤-refl

posSemidef-add : ∀ A B → PosSemidef2 A → PosSemidef2 B → PosSemidef2 (matAdd A B)
posSemidef-add (mkM a00 a01 a10 a11) (mkM b00 b01 b10 b11) hA hB x y =
  let hsum = ℚP.≤-trans (ℚP.≤-reflexive (sym (ℚP.+-identityˡ 0ℚ))) (ℚP.+-mono-≤ (hA x y) (hB x y))
      eq = solve 10 (λ a b c d e f g h x y →
        (x :* (a :* x :+ b :* y) :+ y :* (c :* x :+ d :* y)) :+
        (x :* (e :* x :+ f :* y) :+ y :* (g :* x :+ h :* y)) :=
        x :* ((a :+ e) :* x :+ (b :+ f) :* y) :+ y :* ((c :+ g) :* x :+ (d :+ h) :* y))
        refl a00 a01 a10 a11 b00 b01 b10 b11 x y
  in subst (0ℚ ≤_) eq hsum

map-posSemidef-list : ∀ ks rho → PosSemidef2 rho → PosSemidef2 (matSum (map (λ K → matMul (matMul K rho) (matT K)) ks))
map-posSemidef-list []       _   _    = posSemidef-zero
map-posSemidef-list (K ∷ ks) rho hrho =
  posSemidef-add (matMul (matMul K rho) (matT K))
                 (matSum (map (λ J → matMul (matMul J rho) (matT J)) ks))
                 (posSemidef-map-term K rho hrho)
                 (map-posSemidef-list ks rho hrho)

map-posSemidef : ∀ κ rho → PosSemidef2 rho → PosSemidef2 (krausMap κ rho)
map-posSemidef κ rho hrho = map-posSemidef-list (KrausChannel.ops κ) rho hrho

trace-mul-sum : ∀ rho fs →
  foldr _+_ 0ℚ (map (λ M → matTrace (matMul rho M)) fs) ≡ matTrace (matMul rho (matSum fs))
trace-mul-sum rho [] = sym (cong matTrace (matMul-zero-r rho))
trace-mul-sum rho (M ∷ fs) =
  ≡-trans (cong (matTrace (matMul rho M) +_) (trace-mul-sum rho fs))
    (≡-trans (sym (matTrace-add (matMul rho M) (matMul rho (matSum fs))))
             (sym (cong matTrace (matMul-add-r rho M (matSum fs)))))

trace-map-eq-list : ∀ ks rho →
  matTrace (matSum (map (λ K → matMul (matMul K rho) (matT K)) ks)) ≡
    matTrace (matMul rho (matSum (map (λ K → matMul (matT K) K) ks)))
trace-map-eq-list []       rho = sym (cong matTrace (matMul-zero-r rho))
trace-map-eq-list (K ∷ ks) rho =
  ≡-trans (matTrace-add (matMul (matMul K rho) (matT K)) (matSum (map (λ J → matMul (matMul J rho) (matT J)) ks)))
    (≡-trans (cong (matTrace (matMul (matMul K rho) (matT K)) +_) (trace-map-eq-list ks rho))
      (≡-trans (cong (_+ matTrace (matMul rho (matSum (map (λ J → matMul (matT J) J) ks)))) (matTrace-mul-cycle K rho))
        (≡-trans (sym (matTrace-add (matMul rho (matMul (matT K) K)) (matMul rho (matSum (map (λ J → matMul (matT J) J) ks)))))
                 (sym (cong matTrace (matMul-add-r rho (matMul (matT K) K) (matSum (map (λ J → matMul (matT J) J) ks))))))))

trace-map-eq : ∀ κ rho →
  matTrace (krausMap κ rho) ≡ matTrace (matMul rho (matSum (map (λ K → matMul (matT K) K) (KrausChannel.ops κ))))
trace-map-eq κ rho = trace-map-eq-list (KrausChannel.ops κ) rho

trace-map-one : ∀ κ rho → matTrace rho ≡ 1ℚ → matTrace (krausMap κ rho) ≡ 1ℚ
trace-map-one κ rho htr =
  ≡-trans (trace-map-eq κ rho)
    (≡-trans (cong (λ M → matTrace (matMul rho M)) (KrausChannel.tp κ))
      (≡-trans (cong matTrace (matMul-one-r rho)) htr))

identityChannel : KrausChannel
identityChannel = mkKC (matEye ∷ []) refl

identity-map : ∀ rho → krausMap identityChannel rho ≡ rho
identity-map rho = ≡-trans (matAdd-zero-r (matMul (matMul matEye rho) matEye))
                           (≡-trans (matMul-one-r (matMul matEye rho)) (matMul-one-l rho))

-- ---- Theorems 9-10: Composition ----

compose-map : ∀ (f g : Mat2 → Mat2) (rho : Mat2) → (λ x → g (f x)) rho ≡ g (f rho)
compose-map _ _ _ = refl

apply-compose : ∀ κ₁ κ₂ rho → (λ x → krausMap κ₂ (krausMap κ₁ x)) rho ≡ krausMap κ₂ (krausMap κ₁ rho)
apply-compose _ _ _ = refl

-- ---- Theorems 11-16: Which-path qubit channel ----

pathProjector : Bool → Mat2
pathProjector false = mkM 1ℚ 0ℚ 0ℚ 0ℚ
pathProjector true  = mkM 0ℚ 0ℚ 0ℚ 1ℚ

pathProjector-conjTranspose : ∀ i → matT (pathProjector i) ≡ pathProjector i
pathProjector-conjTranspose false = refl
pathProjector-conjTranspose true  = refl

pathProjector-mul-self : ∀ i → matMul (pathProjector i) (pathProjector i) ≡ pathProjector i
pathProjector-mul-self false = refl
pathProjector-mul-self true  = refl

pathProjector-mul-orthogonal : ∀ {i j} → (i ≡ j → ⊥) → matMul (pathProjector i) (pathProjector j) ≡ matZero
pathProjector-mul-orthogonal {false} {false} h = ⊥-elim (h refl)
pathProjector-mul-orthogonal {false} {true}  _ = refl
pathProjector-mul-orthogonal {true}  {false} _ = refl
pathProjector-mul-orthogonal {true}  {true}  h = ⊥-elim (h refl)

pathProjector-tp-aux : matSum (map (λ K → matMul (matT K) K) (pathProjector false ∷ pathProjector true ∷ [])) ≡ matEye
pathProjector-tp-aux = refl

whichPathChannel : KrausChannel
whichPathChannel = mkKC (pathProjector false ∷ pathProjector true ∷ []) pathProjector-tp-aux

pathProjector-conj-mul-entry : ∀ i a b rho →
  matEntry (matMul (matMul (pathProjector i) rho) (pathProjector i)) a b ≡
    (if eqB a i ∧ eqB b i then matEntry rho i i else 0ℚ)
pathProjector-conj-mul-entry false false false (mkM a b c d) =
  solve 4 (λ a b c d → (con 1ℚ :* a :+ con 0ℚ :* c) :* con 1ℚ :+ (con 1ℚ :* b :+ con 0ℚ :* d) :* con 0ℚ := a) refl a b c d
pathProjector-conj-mul-entry false false true (mkM a b c d) =
  solve 4 (λ a b c d → (con 1ℚ :* a :+ con 0ℚ :* c) :* con 0ℚ :+ (con 1ℚ :* b :+ con 0ℚ :* d) :* con 0ℚ := con 0ℚ) refl a b c d
pathProjector-conj-mul-entry false true false (mkM a b c d) =
  solve 4 (λ a b c d → (con 0ℚ :* a :+ con 0ℚ :* c) :* con 1ℚ :+ (con 0ℚ :* b :+ con 0ℚ :* d) :* con 0ℚ := con 0ℚ) refl a b c d
pathProjector-conj-mul-entry false true true (mkM a b c d) =
  solve 4 (λ a b c d → (con 0ℚ :* a :+ con 0ℚ :* c) :* con 0ℚ :+ (con 0ℚ :* b :+ con 0ℚ :* d) :* con 0ℚ := con 0ℚ) refl a b c d
pathProjector-conj-mul-entry true false false (mkM a b c d) =
  solve 4 (λ a b c d → (con 0ℚ :* a :+ con 0ℚ :* c) :* con 0ℚ :+ (con 0ℚ :* b :+ con 0ℚ :* d) :* con 0ℚ := con 0ℚ) refl a b c d
pathProjector-conj-mul-entry true false true (mkM a b c d) =
  solve 4 (λ a b c d → (con 0ℚ :* a :+ con 0ℚ :* c) :* con 0ℚ :+ (con 0ℚ :* b :+ con 0ℚ :* d) :* con 1ℚ := con 0ℚ) refl a b c d
pathProjector-conj-mul-entry true true false (mkM a b c d) =
  solve 4 (λ a b c d → (con 0ℚ :* a :+ con 1ℚ :* c) :* con 0ℚ :+ (con 0ℚ :* b :+ con 1ℚ :* d) :* con 0ℚ := con 0ℚ) refl a b c d
pathProjector-conj-mul-entry true true true (mkM a b c d) =
  solve 4 (λ a b c d → (con 0ℚ :* a :+ con 1ℚ :* c) :* con 0ℚ :+ (con 0ℚ :* b :+ con 1ℚ :* d) :* con 1ℚ := d) refl a b c d

whichPath-map-eq-diagonal : ∀ rho → krausMap whichPathChannel rho ≡ matDiag (Mat2.m00 rho) (Mat2.m11 rho)
whichPath-map-eq-diagonal (mkM a b c d) =
  mkM-ext
    (solve 4 (λ a b c d → ((con 1ℚ :* a :+ con 0ℚ :* c) :* con 1ℚ :+ (con 1ℚ :* b :+ con 0ℚ :* d) :* con 0ℚ) :+
                          (((con 0ℚ :* a :+ con 0ℚ :* c) :* con 0ℚ :+ (con 0ℚ :* b :+ con 0ℚ :* d) :* con 0ℚ) :+ con 0ℚ) := a) refl a b c d)
    (solve 4 (λ a b c d → ((con 1ℚ :* a :+ con 0ℚ :* c) :* con 0ℚ :+ (con 1ℚ :* b :+ con 0ℚ :* d) :* con 0ℚ) :+
                          (((con 0ℚ :* a :+ con 0ℚ :* c) :* con 0ℚ :+ (con 0ℚ :* b :+ con 0ℚ :* d) :* con 1ℚ) :+ con 0ℚ) := con 0ℚ) refl a b c d)
    (solve 4 (λ a b c d → ((con 0ℚ :* a :+ con 0ℚ :* c) :* con 1ℚ :+ (con 0ℚ :* b :+ con 0ℚ :* d) :* con 0ℚ) :+
                          (((con 0ℚ :* a :+ con 1ℚ :* c) :* con 0ℚ :+ (con 0ℚ :* b :+ con 1ℚ :* d) :* con 0ℚ) :+ con 0ℚ) := con 0ℚ) refl a b c d)
    (solve 4 (λ a b c d → ((con 0ℚ :* a :+ con 0ℚ :* c) :* con 0ℚ :+ (con 0ℚ :* b :+ con 0ℚ :* d) :* con 0ℚ) :+
                          (((con 0ℚ :* a :+ con 1ℚ :* c) :* con 0ℚ :+ (con 0ℚ :* b :+ con 1ℚ :* d) :* con 1ℚ) :+ con 0ℚ) := d) refl a b c d)

whichPath-map-apply-entry : ∀ rho a b →
  matEntry (krausMap whichPathChannel rho) a b ≡ (if eqB a b then matEntry rho a a else 0ℚ)
whichPath-map-apply-entry rho false false = cong Mat2.m00 (whichPath-map-eq-diagonal rho)
whichPath-map-apply-entry rho false true  = cong Mat2.m01 (whichPath-map-eq-diagonal rho)
whichPath-map-apply-entry rho true  false = cong Mat2.m10 (whichPath-map-eq-diagonal rho)
whichPath-map-apply-entry rho true  true  = cong Mat2.m11 (whichPath-map-eq-diagonal rho)

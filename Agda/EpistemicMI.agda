-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
-- UMST-Formal-Double-Slit — EpistemicMI (Agda --safe twin, all 13 theorems).

{-# OPTIONS --safe #-}

module EpistemicMI where

open import Agda.Builtin.Equality using (_≡_; refl)

data PathProbe : Set where
  ppNull      : PathProbe
  ppWhichPath : PathProbe

record MIModel : Set₁ where
  field
    Val        : Set
    zeroV      : Val
    oneV       : Val
    ln2V       : Val
    _⊗_        : Val → Val → Val
    _⊘_        : Val → Val → Val
    _≤V_       : Val → Val → Set
    ≤V-refl    : ∀ x → x ≤V x
    zero≤ln2   : zeroV ≤V ln2V
    div-nn     : ∀ {x} → zeroV ≤V x → zeroV ≤V (x ⊘ ln2V)
    div-le-one : ∀ {x} → x ≤V ln2V → (x ⊘ ln2V) ≤V oneV
    zero-div   : (zeroV ⊘ ln2V) ≡ zeroV
    mul-nn     : ∀ {a b} → zeroV ≤V a → zeroV ≤V b → zeroV ≤V (a ⊗ b)
    mul-le-r   : ∀ {a b} → a ≤V oneV → zeroV ≤V b → (a ⊗ b) ≤V b
    mul-zero-l : ∀ b → (zeroV ⊗ b) ≡ zeroV

module Laws (M : MIModel) where
  open MIModel M

  cong≡ : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
  cong≡ f refl = refl

  trans≡ : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
  trans≡ refl q = q

  record PathMIState : Set where
    constructor mkPMS
    field
      pmsWhichPathMI : Val
      pmsNN          : zeroV ≤V pmsWhichPathMI
      pmsLeLn2       : pmsWhichPathMI ≤V ln2V

  applyWhichPathMIState : PathMIState → PathMIState
  applyWhichPathMIState ρ = ρ

  EpistemicMI : PathProbe → PathMIState → Val
  EpistemicMI ppNull      _ = zeroV
  EpistemicMI ppWhichPath ρ = PathMIState.pmsWhichPathMI ρ

  -- 1. epistemicMI_null
  epistemicMI-null : ∀ ρ → EpistemicMI ppNull ρ ≡ zeroV
  epistemicMI-null _ = refl

  -- 2. epistemicMI_whichPath
  epistemicMI-whichPath : ∀ ρ → EpistemicMI ppWhichPath ρ ≡ PathMIState.pmsWhichPathMI ρ
  epistemicMI-whichPath _ = refl

  -- 3. epistemicMI_nonneg
  epistemicMI-nonneg : ∀ p ρ → zeroV ≤V EpistemicMI p ρ
  epistemicMI-nonneg ppNull      _ = ≤V-refl zeroV
  epistemicMI-nonneg ppWhichPath ρ = PathMIState.pmsNN ρ

  -- 4. epistemicMI_le_log_two
  epistemicMI-le-log-two : ∀ p ρ → EpistemicMI p ρ ≤V ln2V
  epistemicMI-le-log-two ppNull      _ = zero≤ln2
  epistemicMI-le-log-two ppWhichPath ρ = PathMIState.pmsLeLn2 ρ

  epistemicMIBits : PathProbe → PathMIState → Val
  epistemicMIBits p ρ = EpistemicMI p ρ ⊘ ln2V

  pathEntropyBits : PathMIState → Val
  pathEntropyBits ρ = PathMIState.pmsWhichPathMI ρ ⊘ ln2V

  -- 5. epistemicMIBits_nonneg
  epistemicMIBits-nonneg : ∀ p ρ → zeroV ≤V epistemicMIBits p ρ
  epistemicMIBits-nonneg p ρ = div-nn (epistemicMI-nonneg p ρ)

  -- 6. epistemicMIBits_le_one
  epistemicMIBits-le-one : ∀ p ρ → epistemicMIBits p ρ ≤V oneV
  epistemicMIBits-le-one p ρ = div-le-one (epistemicMI-le-log-two p ρ)

  -- 7. epistemicMIBits_null
  epistemicMIBits-null : ∀ ρ → epistemicMIBits ppNull ρ ≡ zeroV
  epistemicMIBits-null _ = zero-div

  -- 8. epistemicMIBits_whichPath
  epistemicMIBits-whichPath : ∀ ρ → epistemicMIBits ppWhichPath ρ ≡ pathEntropyBits ρ
  epistemicMIBits-whichPath _ = refl

  -- 9. epistemicMI_whichPath_apply
  epistemicMI-whichPath-apply :
    ∀ ρ → EpistemicMI ppWhichPath (applyWhichPathMIState ρ) ≡ EpistemicMI ppWhichPath ρ
  epistemicMI-whichPath-apply _ = refl

  epistemicLandauerCost : PathProbe → PathMIState → Val → Val
  epistemicLandauerCost p ρ bitE = epistemicMIBits p ρ ⊗ bitE

  landauerCostDiagonal : PathMIState → Val → Val
  landauerCostDiagonal ρ bitE = pathEntropyBits ρ ⊗ bitE

  -- 10. epistemicLandauerCost_nonneg
  epistemicLandauerCost-nonneg :
    ∀ p ρ bitE → zeroV ≤V bitE → zeroV ≤V epistemicLandauerCost p ρ bitE
  epistemicLandauerCost-nonneg p ρ bitE hb = mul-nn (epistemicMIBits-nonneg p ρ) hb

  -- 11. epistemicLandauerCost_le_landauerBitEnergy
  epistemicLandauerCost-le-landauerBitEnergy :
    ∀ p ρ bitE → zeroV ≤V bitE → epistemicLandauerCost p ρ bitE ≤V bitE
  epistemicLandauerCost-le-landauerBitEnergy p ρ bitE hb = mul-le-r (epistemicMIBits-le-one p ρ) hb

  -- 12. epistemicLandauerCost_null
  epistemicLandauerCost-null : ∀ ρ bitE → epistemicLandauerCost ppNull ρ bitE ≡ zeroV
  epistemicLandauerCost-null _ bitE = trans≡ (cong≡ (_⊗ bitE) zero-div) (mul-zero-l bitE)

  -- 13. epistemicLandauerCost_whichPath
  epistemicLandauerCost-whichPath :
    ∀ ρ bitE → epistemicLandauerCost ppWhichPath ρ bitE ≡ landauerCostDiagonal ρ bitE
  epistemicLandauerCost-whichPath _ _ = refl

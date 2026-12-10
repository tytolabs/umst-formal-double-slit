-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
-- UMST-Formal-Double-Slit — EpistemicSensing (Agda --safe twin, all 30 declarations).

{-# OPTIONS --safe #-}

module EpistemicSensing where

open import Agda.Builtin.Equality using (_≡_; refl)

record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

data _⊎_ (A B : Set) : Set where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

data ⊥ : Set where

⊥-elim : ∀ {A : Set} → ⊥ → A
⊥-elim ()

record Σ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst

data Fin2 : Set where
  F0 : Fin2
  F1 : Fin2

record SensingModel : Set₁ where
  field
    Val     : Set
    zeroV   : Val
    oneV    : Val
    ln2V    : Val
    _⊕_     : Val → Val → Val
    _⊗_     : Val → Val → Val
    _≤V_    : Val → Val → Set
    _<V_    : Val → Val → Set
    ≤V-refl : ∀ x → x ≤V x
    ≤V-trans : ∀ {a b c} → a ≤V b → b ≤V c → a ≤V c
    zero≤one : zeroV ≤V oneV
    add-mono-r : ∀ x {y} → zeroV ≤V y → x ≤V (x ⊕ y)
    mul-nn   : ∀ {a b} → zeroV ≤V a → zeroV ≤V b → zeroV ≤V (a ⊗ b)
    mul-le-r : ∀ {a b} → a ≤V oneV → zeroV ≤V b → (a ⊗ b) ≤V b
    mul-zero-l : ∀ b → (zeroV ⊗ b) ≡ zeroV
    mul-mono-l : ∀ {a b c} → a ≤V b → zeroV ≤V c → (a ⊗ c) ≤V (b ⊗ c)
    lt-not-ge  : ∀ {a b} → a <V b → b ≤V a → ⊥
    dec≤       : ∀ a b → (a ≤V b) ⊎ (b ≤V a)

module Laws (M : SensingModel) where
  open SensingModel M

  record PathState : Set where
    constructor mkPS
    field
      psDist  : Val
      psDiag  : Val
      psVis   : Val
      psInfo  : Val
      distNN  : zeroV ≤V psDist
      distLe1 : psDist ≤V oneV
      diagNN  : zeroV ≤V psDiag
      diagLe  : psDiag ≤V ln2V
      visNN   : zeroV ≤V psVis

  whichPathApplyState : PathState → PathState
  whichPathApplyState ρ =
    mkPS (PathState.psDist ρ) (PathState.psDiag ρ) zeroV (PathState.psInfo ρ ⊕ PathState.psDist ρ)
         (PathState.distNN ρ) (PathState.distLe1 ρ)
         (PathState.diagNN ρ) (PathState.diagLe ρ)
         (≤V-refl zeroV)

  record QuantumProbe : Set where
    constructor mkQP
    field
      qpApply    : PathState → PathState
      qpStrength : PathState → Val
      qpBounds   : ∀ ρ → (zeroV ≤V qpStrength ρ) × (qpStrength ρ ≤V oneV)

  ProbeStrength : QuantumProbe → PathState → Val
  ProbeStrength P ρ = QuantumProbe.qpStrength P ρ

  -- 1. ProbeStrength_nonneg
  ProbeStrength-nonneg : ∀ P ρ → zeroV ≤V ProbeStrength P ρ
  ProbeStrength-nonneg P ρ = _×_.fst (QuantumProbe.qpBounds P ρ)

  -- 2. ProbeStrength_le_one
  ProbeStrength-le-one : ∀ P ρ → ProbeStrength P ρ ≤V oneV
  ProbeStrength-le-one P ρ = _×_.snd (QuantumProbe.qpBounds P ρ)

  whichPathProbe : QuantumProbe
  whichPathProbe =
    mkQP whichPathApplyState PathState.psDist
         (λ ρ → PathState.distNN ρ , PathState.distLe1 ρ)

  -- 3. whichPathProbe_apply
  whichPathProbe-apply : ∀ ρ → QuantumProbe.qpApply whichPathProbe ρ ≡ whichPathApplyState ρ
  whichPathProbe-apply _ = refl

  -- 4. whichPathProbe_strength
  whichPathProbe-strength : ∀ ρ → ProbeStrength whichPathProbe ρ ≡ PathState.psDist ρ
  whichPathProbe-strength _ = refl

  -- 5. IsMaxMIProbeAt (def_prop)
  IsMaxMIProbeAt : (QuantumProbe → Set) → PathState → QuantumProbe → Set
  IsMaxMIProbeAt probes ρ P =
    probes P × (∀ Q → probes Q → ProbeStrength Q ρ ≤V ProbeStrength P ρ)

  -- 6. whichPathProbe_isMax_on_singleton
  whichPathProbe-isMax-on-singleton :
    ∀ ρ → IsMaxMIProbeAt (λ Q → Q ≡ whichPathProbe) ρ whichPathProbe
  whichPathProbe-isMax-on-singleton ρ = refl , λ { .whichPathProbe refl → ≤V-refl (PathState.psDist ρ) }

  -- 7. whichPathProbe_strength_invariant
  whichPathProbe-strength-invariant :
    ∀ ρ → ProbeStrength whichPathProbe (QuantumProbe.qpApply whichPathProbe ρ)
        ≡ ProbeStrength whichPathProbe ρ
  whichPathProbe-strength-invariant _ = refl

  whichPathMI : PathState → Val
  whichPathMI = PathState.psDiag

  -- 8. whichPathMI_nonneg
  whichPathMI-nonneg : ∀ ρ → zeroV ≤V whichPathMI ρ
  whichPathMI-nonneg = PathState.diagNN

  -- 9. whichPathMI_le_log_two
  whichPathMI-le-log-two : ∀ ρ → whichPathMI ρ ≤V ln2V
  whichPathMI-le-log-two = PathState.diagLe

  -- 10. whichPathMI_whichPath_apply
  whichPathMI-whichPath-apply : ∀ ρ → whichPathMI (QuantumProbe.qpApply whichPathProbe ρ) ≡ whichPathMI ρ
  whichPathMI-whichPath-apply _ = refl

  nullProbe : QuantumProbe
  nullProbe = mkQP (λ ρ → ρ) (λ _ → zeroV) (λ _ → ≤V-refl zeroV , zero≤one)

  -- 11. nullProbe_strength
  nullProbe-strength : ∀ ρ → ProbeStrength nullProbe ρ ≡ zeroV
  nullProbe-strength _ = refl

  -- 12. nullProbe_apply
  nullProbe-apply : ∀ ρ → QuantumProbe.qpApply nullProbe ρ ≡ ρ
  nullProbe-apply _ = refl

  -- 13. ProbeDominatesAt (def_prop)
  ProbeDominatesAt : QuantumProbe → QuantumProbe → PathState → Set
  ProbeDominatesAt P Q ρ = ProbeStrength Q ρ ≤V ProbeStrength P ρ

  -- 14. ProbeDominates (def_prop)
  ProbeDominates : QuantumProbe → QuantumProbe → Set
  ProbeDominates P Q = ∀ ρ → ProbeDominatesAt P Q ρ

  -- 15. whichPathProbe_dominates_nullProbe
  whichPathProbe-dominates-nullProbe : ProbeDominates whichPathProbe nullProbe
  whichPathProbe-dominates-nullProbe ρ = PathState.distNN ρ

  -- 16. interference_preserved_nullProbe
  interference-preserved-nullProbe :
    ∀ ρ → PathState.psVis (QuantumProbe.qpApply nullProbe ρ) ≡ PathState.psVis ρ
  interference-preserved-nullProbe _ = refl

  -- 17. collapse_on_whichPathProbe
  collapse-on-whichPathProbe :
    ∀ ρ → PathState.psVis (QuantumProbe.qpApply whichPathProbe ρ) ≡ zeroV
  collapse-on-whichPathProbe _ = refl

  -- 18. whichPathProbe_isMax_on_null_pair
  whichPathProbe-isMax-on-null-pair :
    ∀ ρ → IsMaxMIProbeAt (λ Q → (Q ≡ nullProbe) ⊎ (Q ≡ whichPathProbe)) ρ whichPathProbe
  whichPathProbe-isMax-on-null-pair ρ =
    inr refl ,
    λ { .nullProbe      (inl refl) → PathState.distNN ρ
      ; .whichPathProbe (inr refl) → ≤V-refl (PathState.psDist ρ)
      }

  -- 19. IsMaxProbeIndexAt (def_prop)
  IsMaxProbeIndexAt : ∀ {I : Set} → (I → QuantumProbe) → PathState → I → Set
  IsMaxProbeIndexAt family ρ i = ∀ j → ProbeStrength (family j) ρ ≤V ProbeStrength (family i) ρ

  argmaxFin2 : (Fin2 → QuantumProbe) → PathState → Fin2
  argmaxFin2 f ρ with dec≤ (ProbeStrength (f F0) ρ) (ProbeStrength (f F1) ρ)
  ... | inl _ = F1
  ... | inr _ = F0

  -- 20. argmaxProbeIndexAt_spec
  argmaxProbeIndexAt-spec :
    ∀ (f : Fin2 → QuantumProbe) ρ → IsMaxProbeIndexAt f ρ (argmaxFin2 f ρ)
  argmaxProbeIndexAt-spec f ρ with dec≤ (ProbeStrength (f F0) ρ) (ProbeStrength (f F1) ρ)
  ... | inl h01 = λ { F0 → h01 ; F1 → ≤V-refl (ProbeStrength (f F1) ρ) }
  ... | inr h10 = λ { F0 → ≤V-refl (ProbeStrength (f F0) ρ) ; F1 → h10 }

  -- 21. exists_maxProbeIndexAt
  exists-maxProbeIndexAt :
    ∀ (f : Fin2 → QuantumProbe) ρ → Σ Fin2 (IsMaxProbeIndexAt f ρ)
  exists-maxProbeIndexAt f ρ = argmaxFin2 f ρ , argmaxProbeIndexAt-spec f ρ

  nullWhichFamily : Fin2 → QuantumProbe
  nullWhichFamily F0 = nullProbe
  nullWhichFamily F1 = whichPathProbe

  -- 22. nullWhichFamily_zero
  nullWhichFamily-zero : nullWhichFamily F0 ≡ nullProbe
  nullWhichFamily-zero = refl

  -- 23. nullWhichFamily_one
  nullWhichFamily-one : nullWhichFamily F1 ≡ whichPathProbe
  nullWhichFamily-one = refl

  -- 24. argmax_nullWhichFamily_eq_which_of_pos
  argmax-nullWhichFamily-eq-which-of-pos :
    ∀ ρ → zeroV <V PathState.psDist ρ → argmaxFin2 nullWhichFamily ρ ≡ F1
  argmax-nullWhichFamily-eq-which-of-pos ρ hpos
    with dec≤ (ProbeStrength (nullWhichFamily F0) ρ) (ProbeStrength (nullWhichFamily F1) ρ)
  ... | inl _   = refl
  ... | inr h10 = ⊥-elim (lt-not-ge hpos h10)

  LandauerCostFromProbeStrength : QuantumProbe → PathState → Val → Val
  LandauerCostFromProbeStrength P ρ bitE = ProbeStrength P ρ ⊗ bitE

  -- 25. LandauerCostFromProbeStrength_nonneg
  LandauerCostFromProbeStrength-nonneg :
    ∀ P ρ bitE → zeroV ≤V bitE → zeroV ≤V LandauerCostFromProbeStrength P ρ bitE
  LandauerCostFromProbeStrength-nonneg P ρ bitE hb = mul-nn (ProbeStrength-nonneg P ρ) hb

  -- 26. LandauerCostFromProbeStrength_le_landauerBitEnergy
  LandauerCostFromProbeStrength-le-landauerBitEnergy :
    ∀ P ρ bitE → zeroV ≤V bitE → LandauerCostFromProbeStrength P ρ bitE ≤V bitE
  LandauerCostFromProbeStrength-le-landauerBitEnergy P ρ bitE hb =
    mul-le-r (ProbeStrength-le-one P ρ) hb

  -- 27. LandauerCostFromProbeStrength_nullProbe
  LandauerCostFromProbeStrength-nullProbe :
    ∀ ρ bitE → LandauerCostFromProbeStrength nullProbe ρ bitE ≡ zeroV
  LandauerCostFromProbeStrength-nullProbe _ bitE = mul-zero-l bitE

  -- 28. LandauerCostFromProbeStrength_mono
  LandauerCostFromProbeStrength-mono :
    ∀ P Q ρ bitE → zeroV ≤V bitE →
    ProbeStrength Q ρ ≤V ProbeStrength P ρ →
    LandauerCostFromProbeStrength Q ρ bitE ≤V LandauerCostFromProbeStrength P ρ bitE
  LandauerCostFromProbeStrength-mono _ _ _ _ hb hPQ = mul-mono-l hPQ hb

  -- 29. measurementUpdateWhichPath_info_monotone
  measurementUpdateWhichPath-info-monotone :
    ∀ ρ → PathState.psInfo ρ ≤V PathState.psInfo (whichPathApplyState ρ)
  measurementUpdateWhichPath-info-monotone ρ = add-mono-r (PathState.psInfo ρ) (PathState.distNN ρ)

  -- 30. measurementUpdateWhichPath_visibility_drop
  measurementUpdateWhichPath-visibility-drop :
    ∀ ρ → PathState.psVis (whichPathApplyState ρ) ≤V PathState.psVis ρ
  measurementUpdateWhichPath-visibility-drop ρ = PathState.visNN ρ

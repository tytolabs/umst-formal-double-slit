-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --safe #-}

-- | Constructive Agda twin of Lean/InformationCostIdentity.lean (all 8 theorems).
module InformationCostIdentity where

open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _-_; -_; _≤_; _<_; nonNegative; positive)
import Data.Rational.Properties as ℚP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; subst)
  renaming (trans to ≡-trans)

record ThermalScale : Set where
  field
    kBln2     : ℚ
    kBln2-pos : 0ℚ < kBln2

module InfoCostLaws (S : ThermalScale) where
  open ThermalScale S

  mul-nn : ∀ {x y : ℚ} → 0ℚ ≤ x → 0ℚ ≤ y → 0ℚ ≤ x * y
  mul-nn {x} hx hy =
    subst (_≤ x * _) (ℚP.*-zeroʳ x) (ℚP.*-monoˡ-≤-nonNeg x {{nonNegative hx}} hy)

  mul-pos : ∀ {x y : ℚ} → 0ℚ < x → 0ℚ < y → 0ℚ < x * y
  mul-pos {x} hx hy =
    subst (_< x * _) (ℚP.*-zeroʳ x) (ℚP.*-monoʳ-<-pos x {{positive hx}} hy)

  landauerBitEnergy : ℚ → ℚ
  landauerBitEnergy T = kBln2 * T

  landauerBitEnergy-nonneg : ∀ T → 0ℚ ≤ T → 0ℚ ≤ landauerBitEnergy T
  landauerBitEnergy-nonneg _ hT = mul-nn (ℚP.<⇒≤ kBln2-pos) hT

  landauerBitEnergy-pos : ∀ T → 0ℚ < T → 0ℚ < landauerBitEnergy T
  landauerBitEnergy-pos _ hT = mul-pos kBln2-pos hT

  data PathProbe : Set where
    nullProbe : PathProbe
    whichPath : PathProbe

  record QubitState : Set where
    constructor mkQS
    field
      pathBits    : ℚ
      pathBits-nn : 0ℚ ≤ pathBits
      pathBits-le : pathBits ≤ 1ℚ

  pathEntropyBits : QubitState → ℚ
  pathEntropyBits = QubitState.pathBits

  epistemicMIBits : PathProbe → QubitState → ℚ
  epistemicMIBits nullProbe _   = 0ℚ
  epistemicMIBits whichPath rho = pathEntropyBits rho

  infoEnergyLowerBound : ℚ → ℚ → ℚ
  infoEnergyLowerBound bits T = landauerBitEnergy T * bits

  epistemicLandauerCost : PathProbe → QubitState → ℚ → ℚ
  epistemicLandauerCost p rho T = infoEnergyLowerBound (epistemicMIBits p rho) T

  residualCoherenceCapacity : QubitState → ℚ
  residualCoherenceCapacity rho = 1ℚ - pathEntropyBits rho

  residualCoherenceFromMIBits : ℚ → ℚ
  residualCoherenceFromMIBits b = 1ℚ - b

  -- ---- All 8 Theorems ----

  residualCoherence-eq-one-minus-epistemic-bits : ∀ rho →
    residualCoherenceFromMIBits (epistemicMIBits whichPath rho) ≡ residualCoherenceCapacity rho
  residualCoherence-eq-one-minus-epistemic-bits _ = refl

  epistemic-landauer-as-bit-times-scale : ∀ rho T →
    epistemicLandauerCost whichPath rho T ≡ landauerBitEnergy T * epistemicMIBits whichPath rho
  epistemic-landauer-as-bit-times-scale _ _ = refl

  infoEnergyLowerBound-monotone-bits : ∀ b1 b2 T → 0ℚ ≤ b1 → b1 ≤ b2 → 0ℚ ≤ T →
    infoEnergyLowerBound b1 T ≤ infoEnergyLowerBound b2 T
  infoEnergyLowerBound-monotone-bits _ _ T _ hle hT =
    ℚP.*-monoˡ-≤-nonNeg (landauerBitEnergy T) {{nonNegative (landauerBitEnergy-nonneg T hT)}} hle

  epistemic-landauer-monotone-in-probe-bits : ∀ p q rho sigma T → 0ℚ ≤ T →
    epistemicMIBits p rho ≤ epistemicMIBits q sigma →
    epistemicLandauerCost p rho T ≤ epistemicLandauerCost q sigma T
  epistemic-landauer-monotone-in-probe-bits p q rho sigma T hT hbits =
    ℚP.*-monoˡ-≤-nonNeg (landauerBitEnergy T) {{nonNegative (landauerBitEnergy-nonneg T hT)}} hbits

  landauer-ratio-le-one-minus-residual : ∀ rho T Q ratio →
    0ℚ < T → landauerBitEnergy T * ratio ≡ Q →
    epistemicLandauerCost whichPath rho T ≤ Q →
    epistemicMIBits whichPath rho ≤ ratio
  landauer-ratio-le-one-minus-residual rho T Q ratio hT hratio hQ =
    ℚP.*-cancelˡ-≤-pos (landauerBitEnergy T) {{positive (landauerBitEnergy-pos T hT)}}
      (subst (landauerBitEnergy T * epistemicMIBits whichPath rho ≤_) (sym hratio) hQ)

  residual-antitone-in-path-bits : ∀ b1 b2 → b1 ≤ b2 → 1ℚ - b2 ≤ 1ℚ - b1
  residual-antitone-in-path-bits _ _ hle = ℚP.+-monoʳ-≤ 1ℚ (ℚP.neg-antimono-≤ hle)

  one-minus-ratio-le-residualCoherence : ∀ rho T Q ratio →
    0ℚ < T → landauerBitEnergy T * ratio ≡ Q →
    epistemicLandauerCost whichPath rho T ≤ Q →
    1ℚ - ratio ≤ residualCoherenceCapacity rho
  one-minus-ratio-le-residualCoherence rho T Q ratio hT hratio hQ =
    residual-antitone-in-path-bits (epistemicMIBits whichPath rho) ratio
      (landauer-ratio-le-one-minus-residual rho T Q ratio hT hratio hQ)

  residualCoherence-antitone-pathEntropyBits : ∀ rho sigma →
    pathEntropyBits rho ≤ pathEntropyBits sigma →
    residualCoherenceCapacity sigma ≤ residualCoherenceCapacity rho
  residualCoherence-antitone-pathEntropyBits rho sigma hle =
    residual-antitone-in-path-bits (pathEntropyBits rho) (pathEntropyBits sigma) hle

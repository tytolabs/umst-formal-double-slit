-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
-- UMST-Formal-Double-Slit — EpistemicTraceDrivenCalibrationWitness (Agda --safe twin, 2 theorems).

{-# OPTIONS --safe #-}

module EpistemicTraceDrivenCalibrationWitness where

record CalModel : Set₁ where
  field
    Val     : Set
    zeroV   : Val
    _⊕_     : Val → Val → Val
    _⊖_     : Val → Val → Val
    _⊗_     : Val → Val → Val
    _⊘_     : Val → Val → Val
    absV    : Val → Val
    _≤V_    : Val → Val → Set
    abs-nn  : ∀ x → zeroV ≤V absV x
    add-nn  : ∀ {a b} → zeroV ≤V a → zeroV ≤V b → zeroV ≤V (a ⊕ b)
    mul-nn  : ∀ {a b} → zeroV ≤V a → zeroV ≤V b → zeroV ≤V (a ⊗ b)
    div-nn  : ∀ {a b} → zeroV ≤V a → zeroV ≤V b → zeroV ≤V (a ⊘ b)
    cal-diff-le :
      ∀ (aggMI aggCost cumMI cumCost eMI eCost bitE lam : Val) →
      zeroV ≤V bitE →
      absV (aggMI ⊖ cumMI) ≤V eMI →
      absV (aggCost ⊖ cumCost) ≤V eCost →
      absV ((aggMI ⊖ (lam ⊗ (aggCost ⊘ bitE))) ⊖ (cumMI ⊖ (lam ⊗ (cumCost ⊘ bitE))))
        ≤V (eMI ⊕ ((absV lam ⊗ eCost) ⊘ bitE))

module Laws (M : CalModel) where
  open CalModel M

  record SolverCalibration : Set where
    constructor mkCal
    field
      epsMIAgg   : Val
      epsCostAgg : Val
      epsMINN    : zeroV ≤V epsMIAgg
      epsCostNN  : zeroV ≤V epsCostAgg

  record TraceCalibrationWitnessAt (cal : SolverCalibration) : Set where
    constructor mkWitness
    field
      aggMI   : Val
      aggCost : Val
      cumMI   : Val
      cumCost : Val
      hMI     : absV (aggMI ⊖ cumMI) ≤V SolverCalibration.epsMIAgg cal
      hCost   : absV (aggCost ⊖ cumCost) ≤V SolverCalibration.epsCostAgg cal

  traceUtility : Val → Val → Val → Val → Val
  traceUtility mi cost bitE lam = mi ⊖ (lam ⊗ (cost ⊘ bitE))

  utilityApproxBound : Val → Val → Val → Val → Val
  utilityApproxBound eMI eCost bitE lam = eMI ⊕ ((absV lam ⊗ eCost) ⊘ bitE)

  -- 1. traceCalibrationWitnessAt_utility_diff_le
  traceCalibrationWitnessAt-utility-diff-le :
    ∀ cal (w : TraceCalibrationWitnessAt cal) bitE lam → zeroV ≤V bitE →
    absV (traceUtility (TraceCalibrationWitnessAt.aggMI w) (TraceCalibrationWitnessAt.aggCost w) bitE lam
          ⊖ traceUtility (TraceCalibrationWitnessAt.cumMI w) (TraceCalibrationWitnessAt.cumCost w) bitE lam)
      ≤V utilityApproxBound (SolverCalibration.epsMIAgg cal) (SolverCalibration.epsCostAgg cal) bitE lam
  traceCalibrationWitnessAt-utility-diff-le cal w bitE lam hbitE =
    cal-diff-le
      (TraceCalibrationWitnessAt.aggMI w) (TraceCalibrationWitnessAt.aggCost w)
      (TraceCalibrationWitnessAt.cumMI w) (TraceCalibrationWitnessAt.cumCost w)
      (SolverCalibration.epsMIAgg cal) (SolverCalibration.epsCostAgg cal)
      bitE lam hbitE
      (TraceCalibrationWitnessAt.hMI w) (TraceCalibrationWitnessAt.hCost w)

  -- 2. traceCalibrationWitnessAt_bound_nonneg
  traceCalibrationWitnessAt-bound-nonneg :
    ∀ cal (w : TraceCalibrationWitnessAt cal) bitE lam → zeroV ≤V bitE →
    zeroV ≤V utilityApproxBound (SolverCalibration.epsMIAgg cal) (SolverCalibration.epsCostAgg cal) bitE lam
  traceCalibrationWitnessAt-bound-nonneg cal _ bitE lam hbitE =
    add-nn
      (SolverCalibration.epsMINN cal)
      (div-nn (mul-nn (abs-nn lam) (SolverCalibration.epsCostNN cal)) hbitE)

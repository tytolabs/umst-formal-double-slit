-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple"        @-}
-- |
-- LiquidHaskell twin of @Lean/EpistemicTraceDrivenCalibrationWitness.lean@
-- over exact rationals (all 2 theorems).
module EpistemicTraceDrivenCalibrationWitness
  ( absQ
  , utilityApproxBound
  , traceCalibrationWitnessAtUtilityDiffLe
  , traceCalibrationWitnessAtBoundNonneg
  ) where

import Data.Ratio (Ratio)

{-@ embed Ratio * as real @-}

{-@ inline absQ @-}
absQ :: Ratio Integer -> Ratio Integer
absQ x = if x >= x - x then x else (x - x) - x

{-@ inline utilityApproxBound @-}
utilityApproxBound :: Ratio Integer -> Ratio Integer -> Ratio Integer
utilityApproxBound epsMI scaledCostBound = epsMI + scaledCostBound

-- | 1. Twin of @traceCalibrationWitnessAt_utility_diff_le@.
--   With normalized cost terms @cAgg = lam * (aggCost / bitE)@ and @cCum = lam * (cumCost / bitE)@
--   bounded by @scaledCostBound = |lam| * epsCostAgg / bitE@,
--   @|(aggMI - cAgg) - (cumMI - cCum)| <= epsMIAgg + scaledCostBound@.
{-@ traceCalibrationWitnessAtUtilityDiffLe
      :: epsMI:{Rational | 0 <= epsMI}
      -> scaledCostBound:{Rational | 0 <= scaledCostBound}
      -> aggMI:Rational
      -> cumMI:{Rational | absQ (aggMI - cumMI) <= epsMI}
      -> cAgg:Rational
      -> cCum:{Rational | absQ (cAgg - cCum) <= scaledCostBound}
      -> { absQ ((aggMI - cAgg) - (cumMI - cCum))
             <= utilityApproxBound epsMI scaledCostBound }
@-}
traceCalibrationWitnessAtUtilityDiffLe
  :: Rational -> Rational -> Rational -> Rational -> Rational -> Rational -> ()
traceCalibrationWitnessAtUtilityDiffLe _ _ _ _ _ _ = ()

-- | 2. Twin of @traceCalibrationWitnessAt_bound_nonneg@.
{-@ traceCalibrationWitnessAtBoundNonneg
      :: epsMI:{Rational | 0 <= epsMI}
      -> scaledCostBound:{Rational | 0 <= scaledCostBound}
      -> { 0 <= utilityApproxBound epsMI scaledCostBound }
@-}
traceCalibrationWitnessAtBoundNonneg :: Rational -> Rational -> ()
traceCalibrationWitnessAtBoundNonneg _ _ = ()

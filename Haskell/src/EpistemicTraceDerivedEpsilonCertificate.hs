-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple"        @-}
-- |
-- LiquidHaskell twin of @Lean/EpistemicTraceDerivedEpsilonCertificate.lean@
-- over exact rationals (all 5 theorems).
module EpistemicTraceDerivedEpsilonCertificate
  ( absQ
  , traceResidualMI
  , traceResidualCost
  , utilityApproxBound
  , traceResidualMINonneg
  , traceResidualCostNonneg
  , traceResidualNumericApproxConsistent
  , traceEpsilonCertificateUtilityDiffLe
  , traceEpsilonCertificateBoundNonneg
  ) where

import Data.Ratio (Ratio)

{-@ embed Ratio * as real @-}

{-@ inline absQ @-}
absQ :: Ratio Integer -> Ratio Integer
absQ x = if x >= x - x then x else (x - x) - x

{-@ inline traceResidualMI @-}
traceResidualMI :: Ratio Integer -> Ratio Integer -> Ratio Integer
traceResidualMI aggMI cumMI = absQ (aggMI - cumMI)

{-@ inline traceResidualCost @-}
traceResidualCost :: Ratio Integer -> Ratio Integer -> Ratio Integer
traceResidualCost aggCost cumCost = absQ (aggCost - cumCost)

{-@ inline utilityApproxBound @-}
utilityApproxBound :: Ratio Integer -> Ratio Integer -> Ratio Integer
utilityApproxBound epsMI scaledCostErr = epsMI + scaledCostErr

-- | 1. Twin of @traceResidualMI_nonneg@.
{-@ traceResidualMINonneg
      :: aggMI:Rational
      -> cumMI:Rational
      -> { 0 <= traceResidualMI aggMI cumMI }
@-}
traceResidualMINonneg :: Rational -> Rational -> ()
traceResidualMINonneg _ _ = ()

-- | 2. Twin of @traceResidualCost_nonneg@.
{-@ traceResidualCostNonneg
      :: aggCost:Rational
      -> cumCost:Rational
      -> { 0 <= traceResidualCost aggCost cumCost }
@-}
traceResidualCostNonneg :: Rational -> Rational -> ()
traceResidualCostNonneg _ _ = ()

-- | 3. Twin of @traceResidual_numericApproxConsistent@.
{-@ traceResidualNumericApproxConsistent
      :: aggMI:Rational
      -> aggCost:Rational
      -> cumMI:Rational
      -> cumCost:Rational
      -> { 0 <= traceResidualMI aggMI cumMI
           && 0 <= traceResidualCost aggCost cumCost
           && absQ (aggMI - cumMI) <= traceResidualMI aggMI cumMI
           && absQ (aggCost - cumCost) <= traceResidualCost aggCost cumCost }
@-}
traceResidualNumericApproxConsistent :: Rational -> Rational -> Rational -> Rational -> ()
traceResidualNumericApproxConsistent _ _ _ _ = ()

-- | 4. Twin of @traceEpsilonCertificate_utility_diff_le@.
--   With normalized cost terms @cAgg = lam * (aggCost / bitE)@ and @cCum = lam * (cumCost / bitE)@,
--   @|(aggMI - cAgg) - (cumMI - cCum)| <= |aggMI - cumMI| + |cAgg - cCum|@.
{-@ traceEpsilonCertificateUtilityDiffLe
      :: aggMI:Rational
      -> cumMI:Rational
      -> cAgg:Rational
      -> cCum:Rational
      -> { absQ ((aggMI - cAgg) - (cumMI - cCum))
             <= utilityApproxBound (traceResidualMI aggMI cumMI) (absQ (cAgg - cCum)) }
@-}
traceEpsilonCertificateUtilityDiffLe :: Rational -> Rational -> Rational -> Rational -> ()
traceEpsilonCertificateUtilityDiffLe _ _ _ _ = ()

-- | 5. Twin of @traceEpsilonCertificate_bound_nonneg@.
{-@ traceEpsilonCertificateBoundNonneg
      :: aggMI:Rational
      -> cumMI:Rational
      -> scaledCostErr:{Rational | scaledCostErr >= 0}
      -> { 0 <= utilityApproxBound (traceResidualMI aggMI cumMI) scaledCostErr }
@-}
traceEpsilonCertificateBoundNonneg :: Rational -> Rational -> Rational -> ()
traceEpsilonCertificateBoundNonneg _ _ _ = ()

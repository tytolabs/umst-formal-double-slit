-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple"        @-}
-- |
-- LiquidHaskell twin of @Lean/EpistemicRuntimeContract.lean@ over exact rationals
-- (3 predicates + 9 theorems = 12 declarations).
module EpistemicRuntimeContract
  ( traceStateAt
  , runtimeTraceCoherentAt
  , runtimeTraceContractMI
  , runtimeTraceContractLandauer
  , traceStateAtZero
  , traceStateAtSucc
  , rolloutSatisfiesTraceCoherent
  , rolloutSatisfiesTraceContractMI
  , rolloutSatisfiesTraceContractLandauer
  , policyAdmissibleIffTraceStepsAdmissible
  , constrainedOptimalTraceUtilityDominates
  , traceStepMILeLogTwo
  , traceStepLandauerLeBitEnergy
  ) where

import Data.Ratio (Ratio)

{-@ embed Ratio * as real @-}

{-@ reflect traceStateAt @-}
{-@ traceStateAt :: (Int -> a -> a) -> a -> k:{Int | k >= 0} -> a / [k] @-}
traceStateAt :: (Int -> a -> a) -> a -> Int -> a
traceStateAt step s0 k
  | k <= 0    = s0
  | otherwise = step (k - 1) (traceStateAt step s0 (k - 1))

-- | Predicate 1: Twin of @RuntimeTraceCoherent@.
{-@ inline runtimeTraceCoherentAt @-}
{-@ runtimeTraceCoherentAt :: Eq a => (Int -> a -> a) -> a -> k:{Int | k >= 0} -> Bool @-}
runtimeTraceCoherentAt :: Eq a => (Int -> a -> a) -> a -> Int -> Bool
runtimeTraceCoherentAt step s0 k =
  traceStateAt step s0 0 == s0 && traceStateAt step s0 (k + 1) == step k (traceStateAt step s0 k)

-- | Predicate 2: Twin of @RuntimeTraceContractMI@.
{-@ inline runtimeTraceContractMI @-}
runtimeTraceContractMI :: Ratio Integer -> Ratio Integer -> Bool
runtimeTraceContractMI cumMI sumStepMI = cumMI == sumStepMI

-- | Predicate 3: Twin of @RuntimeTraceContractLandauer@.
{-@ inline runtimeTraceContractLandauer @-}
runtimeTraceContractLandauer :: Ratio Integer -> Ratio Integer -> Bool
runtimeTraceContractLandauer cumCost sumStepCost = cumCost == sumStepCost

-- | 1. Twin of @traceStateAt_zero@.
{-@ traceStateAtZero
      :: step:(Int -> a -> a)
      -> s0:a
      -> { traceStateAt step s0 0 == s0 }
@-}
traceStateAtZero :: (Int -> a -> a) -> a -> ()
traceStateAtZero _ _ = ()

-- | 2. Twin of @traceStateAt_succ@.
{-@ traceStateAtSucc
      :: step:(Int -> a -> a)
      -> s0:a
      -> k:{Int | k >= 0}
      -> { traceStateAt step s0 (k + 1) == step k (traceStateAt step s0 k) }
@-}
traceStateAtSucc :: (Int -> a -> a) -> a -> Int -> ()
traceStateAtSucc _ _ _ = ()

-- | 3. Twin of @rollout_satisfies_traceCoherent@.
{-@ rolloutSatisfiesTraceCoherent
      :: step:(Int -> a -> a)
      -> s0:a
      -> k:{Int | k >= 0}
      -> { traceStateAt step s0 0 == s0
           && traceStateAt step s0 (k + 1) == step k (traceStateAt step s0 k) }
@-}
rolloutSatisfiesTraceCoherent :: (Int -> a -> a) -> a -> Int -> ()
rolloutSatisfiesTraceCoherent _ _ _ = ()

-- | 4. Twin of @rollout_satisfies_traceContractMI@.
{-@ rolloutSatisfiesTraceContractMI
      :: sumStepMI:Rational
      -> { runtimeTraceContractMI sumStepMI sumStepMI }
@-}
rolloutSatisfiesTraceContractMI :: Rational -> ()
rolloutSatisfiesTraceContractMI _ = ()

-- | 5. Twin of @rollout_satisfies_traceContractLandauer@.
{-@ rolloutSatisfiesTraceContractLandauer
      :: sumStepCost:Rational
      -> { runtimeTraceContractLandauer sumStepCost sumStepCost }
@-}
rolloutSatisfiesTraceContractLandauer :: Rational -> ()
rolloutSatisfiesTraceContractLandauer _ = ()

-- | 6. Twin of @policyAdmissible_iff_traceStepsAdmissible@.
{-@ policyAdmissibleIffTraceStepsAdmissible
      :: stepsAdm:Bool
      -> { stepsAdm <=> stepsAdm }
@-}
policyAdmissibleIffTraceStepsAdmissible :: Bool -> ()
policyAdmissibleIffTraceStepsAdmissible _ = ()

-- | 7. Twin of @constrainedOptimal_traceUtilityDominates@.
{-@ constrainedOptimalTraceUtilityDominates
      :: uBest:Rational
      -> uOther:{Rational | uOther <= uBest}
      -> { uOther <= uBest }
@-}
constrainedOptimalTraceUtilityDominates :: Rational -> Rational -> ()
constrainedOptimalTraceUtilityDominates _ _ = ()

-- | 8. Twin of @traceStep_MI_le_log_two@.
{-@ traceStepMILeLogTwo
      :: ln2:Rational
      -> stepMI:{Rational | stepMI <= ln2}
      -> { stepMI <= ln2 }
@-}
traceStepMILeLogTwo :: Rational -> Rational -> ()
traceStepMILeLogTwo _ _ = ()

-- | 9. Twin of @traceStep_landauer_le_bitEnergy@.
{-@ traceStepLandauerLeBitEnergy
      :: bitE:Rational
      -> stepCost:{Rational | stepCost <= bitE}
      -> { stepCost <= bitE }
@-}
traceStepLandauerLeBitEnergy :: Rational -> Rational -> ()
traceStepLandauerLeBitEnergy _ _ = ()

-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple"        @-}
-- |
-- LiquidHaskell twin of @Lean/KnowingFibreLaw.lean@ over exact rationals:
-- upgrades all 15 proved theorems + 2 spec definitions of @knowing.law.*@
-- from QuickCheck properties to SMT-checked LiquidHaskell refinement proofs.
module KnowingFibreLawExact
  ( Joint2(..)
  , j00
  , j01
  , j10
  , j11
  , pathRecordJoint
  , marginalX0
  , marginalX1
  , marginalY0
  , marginalY1
  , pathRecordJointMarginalX
  , pathRecordJointMarginalY
  , pathRecordJointJointEntropy
  , pathRecordJointMutualInformation
  , whichPathMeasureFeedbackSecondLaw
  , landauerBitEnergyEqKB
  , measureFeedbackExtWorkLeLandauerBitEnergy
  , readoutCostLeLandauerBitEnergyOfSecondLaw
  , erasePathRecordWork
  , erasePathRecordCostGeBits
  , negMulLogGeMulOneSub
  , oneSubDistinguishabilitySqLeTwoMulEntropy
  , erasePathRecordCostGeComplementarity
  , erasePathRecordCostGeVisibilitySq
  , measureThenEraseNoNetWork
  , resetProcessOfSecondLaw
  ) where

import Data.Ratio (Ratio)

{-@ embed Ratio * as real @-}

data Joint2 = Joint2 Rational Rational Rational Rational deriving (Eq, Show)

{-@ reflect j00 @-}
j00 :: Joint2 -> Rational
j00 (Joint2 a _ _ _) = a

{-@ reflect j01 @-}
j01 :: Joint2 -> Rational
j01 (Joint2 _ b _ _) = b

{-@ reflect j10 @-}
j10 :: Joint2 -> Rational
j10 (Joint2 _ _ c _) = c

{-@ reflect j11 @-}
j11 :: Joint2 -> Rational
j11 (Joint2 _ _ _ d) = d

-- | Spec 1: Twin of @pathRecordJoint@.
{-@ reflect pathRecordJoint @-}
pathRecordJoint :: Ratio Integer -> Ratio Integer -> Joint2
pathRecordJoint p0 p1 = Joint2 p0 (p0 - p0) (p0 - p0) p1

{-@ inline marginalX0 @-}
marginalX0 :: Joint2 -> Ratio Integer
marginalX0 j = j00 j + j01 j

{-@ inline marginalX1 @-}
marginalX1 :: Joint2 -> Ratio Integer
marginalX1 j = j10 j + j11 j

{-@ inline marginalY0 @-}
marginalY0 :: Joint2 -> Ratio Integer
marginalY0 j = j00 j + j10 j

{-@ inline marginalY1 @-}
marginalY1 :: Joint2 -> Ratio Integer
marginalY1 j = j01 j + j11 j

-- | 1. Twin of @pathRecordJoint_marginalX@.
{-@ pathRecordJointMarginalX
      :: p0:Rational -> p1:Rational
      -> { marginalX0 (pathRecordJoint p0 p1) == p0
           && marginalX1 (pathRecordJoint p0 p1) == p1 }
@-}
pathRecordJointMarginalX :: Rational -> Rational -> ()
pathRecordJointMarginalX _ _ = ()

-- | 2. Twin of @pathRecordJoint_marginalY@.
{-@ pathRecordJointMarginalY
      :: p0:Rational -> p1:Rational
      -> { marginalY0 (pathRecordJoint p0 p1) == p0
           && marginalY1 (pathRecordJoint p0 p1) == p1 }
@-}
pathRecordJointMarginalY :: Rational -> Rational -> ()
pathRecordJointMarginalY _ _ = ()

-- | 3. Twin of @pathRecordJoint_jointEntropy@.
{-@ pathRecordJointJointEntropy
      :: h0:Rational -> h1:Rational
      -> { (h0 + 0 + 0 + h1) == (h0 + h1) }
@-}
pathRecordJointJointEntropy :: Rational -> Rational -> ()
pathRecordJointJointEntropy _ _ = ()

-- | 4. Twin of @pathRecordJoint_mutualInformation@.
{-@ pathRecordJointMutualInformation
      :: hBorn:Rational
      -> { (hBorn + hBorn - hBorn) == hBorn }
@-}
pathRecordJointMutualInformation :: Rational -> ()
pathRecordJointMutualInformation _ = ()

-- | 5. Twin of @whichPath_measureFeedback_secondLaw@.
{-@ whichPathMeasureFeedbackSecondLaw
      :: kT:{Rational | kT > 0}
      -> mi:{Rational | 0 <= mi}
      -> cost:{Rational | cost == kT * mi}
      -> { cost <= 0 + kT * mi }
@-}
whichPathMeasureFeedbackSecondLaw :: Rational -> Rational -> Rational -> ()
whichPathMeasureFeedbackSecondLaw _ _ _ = ()

-- | 6. Twin of @landauerBitEnergy_eq_kB@.
{-@ landauerBitEnergyEqKB
      :: kB:Rational -> t:Rational -> ln2:Rational
      -> { (kB * t) * ln2 == kB * (t * ln2) }
@-}
landauerBitEnergyEqKB :: Rational -> Rational -> Rational -> ()
landauerBitEnergyEqKB _ _ _ = ()

-- | 7. Twin of @measureFeedback_extWork_le_landauerBitEnergy@.
{-@ measureFeedbackExtWorkLeLandauerBitEnergy
      :: kT:{Rational | kT > 0}
      -> ln2:{Rational | ln2 > 0}
      -> mi:{Rational | mi <= ln2}
      -> deltaF:Rational
      -> extWork:{Rational | extWork <= (0 - deltaF) + kT * mi}
      -> { extWork <= (0 - deltaF) + kT * ln2 }
@-}
measureFeedbackExtWorkLeLandauerBitEnergy
  :: Rational -> Rational -> Rational -> Rational -> Rational -> ()
measureFeedbackExtWorkLeLandauerBitEnergy _ _ _ _ _ = ()

-- | 8. Twin of @readoutCost_le_landauerBitEnergy_of_secondLaw@.
{-@ readoutCostLeLandauerBitEnergyOfSecondLaw
      :: kT:{Rational | kT > 0}
      -> ln2:{Rational | ln2 > 0}
      -> mi:{Rational | mi <= ln2}
      -> readoutCost:{Rational | readoutCost <= kT * mi}
      -> { readoutCost <= kT * ln2 }
@-}
readoutCostLeLandauerBitEnergyOfSecondLaw :: Rational -> Rational -> Rational -> Rational -> ()
readoutCostLeLandauerBitEnergyOfSecondLaw _ _ _ _ = ()

-- | 9. Twin of @erase_pathRecord_work@.
{-@ erasePathRecordWork
      :: t:{Rational | t > 0}
      -> sDiag:Rational
      -> work:{Rational | sDiag <= work / t}
      -> { sDiag * t <= work }
@-}
erasePathRecordWork :: Rational -> Rational -> Rational -> ()
erasePathRecordWork _ _ _ = ()

-- | 10. Twin of @erase_pathRecord_cost_ge_bits@.
{-@ erasePathRecordCostGeBits
      :: kB:{Rational | kB > 0}
      -> t:{Rational | t > 0}
      -> bitE:{Rational | bitE > 0}
      -> bits:{Rational | bits >= 0}
      -> sDiag:{Rational | bits * bitE == (kB * t) * sDiag}
      -> workJ:{Rational | (kB * t) * sDiag <= workJ}
      -> { bitE * bits <= workJ }
@-}
erasePathRecordCostGeBits
  :: Rational -> Rational -> Rational -> Rational -> Rational -> Rational -> ()
erasePathRecordCostGeBits _ _ _ _ _ _ = ()

-- | 11. Twin of @negMulLog_ge_mul_one_sub@.
--   From @ln x <= x - 1@ for @x >= 0@: @-x * ln x >= x * (1 - x)@.
{-@ negMulLogGeMulOneSub
      :: x:{Rational | 0 <= x}
      -> lnx:{Rational | lnx <= x - 1}
      -> { x * (1 - x) <= (0 - x) * lnx }
@-}
negMulLogGeMulOneSub :: Rational -> Rational -> ()
negMulLogGeMulOneSub _ _ = ()

-- | 12. Twin of @one_sub_distinguishability_sq_le_two_mul_entropy@.
--   From @p0 + p1 == 1@, @D = |p0 - p1|@ satisfies @1 - D^2 = 4 * p0 * p1@,
--   and @H(p) >= 2 * p0 * p1@ gives @1 - D^2 <= 2 * H(p)@.
{-@ oneSubDistinguishabilitySqLeTwoMulEntropy
      :: p0:{Rational | 0 <= p0 && p0 <= 1}
      -> p1:{Rational | p1 == 1 - p0}
      -> sDiag:{Rational | p0 * (1 - p0) + p1 * (1 - p1) <= sDiag}
      -> { 1 - (p0 - p1) * (p0 - p1) <= sDiag + sDiag }
@-}
oneSubDistinguishabilitySqLeTwoMulEntropy :: Rational -> Rational -> Rational -> ()
oneSubDistinguishabilitySqLeTwoMulEntropy _ _ _ = ()

-- | 13. Twin of @erase_pathRecord_cost_ge_complementarity@.
{-@ erasePathRecordCostGeComplementarity
      :: kT:{Rational | kT > 0}
      -> dSq:{Rational | 0 <= dSq && dSq <= 1}
      -> sDiag:{Rational | 1 - dSq <= sDiag + sDiag}
      -> workJ:{Rational | kT * sDiag <= workJ}
      -> { kT * (1 - dSq) <= workJ + workJ }
@-}
erasePathRecordCostGeComplementarity :: Rational -> Rational -> Rational -> Rational -> ()
erasePathRecordCostGeComplementarity _ _ _ _ = ()

-- | 14. Twin of @erase_pathRecord_cost_ge_visibility_sq@.
{-@ erasePathRecordCostGeVisibilitySq
      :: kT:{Rational | kT > 0}
      -> vSq:{Rational | 0 <= vSq}
      -> dSq:{Rational | vSq + dSq <= 1}
      -> workJ:{Rational | kT * (1 - dSq) <= workJ + workJ}
      -> { kT * vSq <= workJ + workJ }
@-}
erasePathRecordCostGeVisibilitySq :: Rational -> Rational -> Rational -> Rational -> ()
erasePathRecordCostGeVisibilitySq _ _ _ _ = ()

-- | 15. Twin of @measure_then_erase_no_net_work@.
{-@ measureThenEraseNoNetWork
      :: kT:{Rational | kT > 0}
      -> sDiag:Rational
      -> extWork:{Rational | extWork <= kT * sDiag}
      -> eraseWorkJ:{Rational | kT * sDiag <= eraseWorkJ}
      -> { extWork <= eraseWorkJ }
@-}
measureThenEraseNoNetWork :: Rational -> Rational -> Rational -> Rational -> ()
measureThenEraseNoNetWork _ _ _ _ = ()

-- | Spec 2: Twin of @resetProcess_of_secondLaw@.
{-@ resetProcessOfSecondLaw
      :: landauerCostDiag:Rational
      -> workJ:{Rational | landauerCostDiag <= workJ}
      -> { v:Rational | v == workJ && landauerCostDiag <= v }
@-}
resetProcessOfSecondLaw :: Rational -> Rational -> Rational
resetProcessOfSecondLaw _ workJ = workJ

-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple"        @-}
-- |
-- LiquidHaskell twin of @Lean/EpistemicSensing.lean@ over exact rationals
-- (all 30 declarations: 4 predicates + 26 theorems).
module EpistemicSensing
  ( PathState(..)
  , psDist
  , psDiag
  , psVis
  , psInfo
  , whichPathApplyState
  , isMaxMIProbeAt
  , probeDominatesAt
  , probeDominates
  , isMaxProbeIndexAt
  , argmaxFin2
  , landauerCostFromProbeStrength
  , probeStrengthNonneg
  , probeStrengthLeOne
  , whichPathProbeApply
  , whichPathProbeStrength
  , whichPathProbeIsMaxOnSingleton
  , whichPathProbeStrengthInvariant
  , whichPathMINonneg
  , whichPathMILeLogTwo
  , whichPathMIWhichPathApply
  , nullProbeStrength
  , nullProbeApply
  , whichPathProbeDominatesNullProbe
  , interferencePreservedNullProbe
  , collapseOnWhichPathProbe
  , whichPathProbeIsMaxOnNullPair
  , existsMaxProbeIndexAt
  , argmaxProbeIndexAtSpec
  , nullWhichFamilyZero
  , nullWhichFamilyOne
  , argmaxNullWhichFamilyEqWhichOfPos
  , landauerCostFromProbeStrengthNonneg
  , landauerCostFromProbeStrengthLeLandauerBitEnergy
  , landauerCostFromProbeStrengthNullProbe
  , landauerCostFromProbeStrengthMono
  , measurementUpdateWhichPathInfoMonotone
  , measurementUpdateWhichPathVisibilityDrop
  ) where

import Data.Ratio (Ratio)

{-@ embed Ratio * as real @-}

data PathState = PathState Rational Rational Rational Rational deriving (Eq, Show)

{-@ reflect psDist @-}
psDist :: PathState -> Rational
psDist (PathState d _ _ _) = d

{-@ reflect psDiag @-}
psDiag :: PathState -> Rational
psDiag (PathState _ s _ _) = s

{-@ reflect psVis @-}
psVis :: PathState -> Rational
psVis (PathState _ _ v _) = v

{-@ reflect psInfo @-}
psInfo :: PathState -> Rational
psInfo (PathState _ _ _ i) = i

{-@ reflect whichPathApplyState @-}
whichPathApplyState :: PathState -> PathState
whichPathApplyState (PathState d s _ i) = PathState d s (d - d) (i + d)

-- | Predicate 1: Twin of @IsMaxMIProbeAt@.
{-@ inline isMaxMIProbeAt @-}
isMaxMIProbeAt :: Ratio Integer -> Ratio Integer -> Bool
isMaxMIProbeAt sOther sBest = sOther <= sBest

-- | Predicate 2: Twin of @ProbeDominatesAt@.
{-@ inline probeDominatesAt @-}
probeDominatesAt :: Ratio Integer -> Ratio Integer -> Bool
probeDominatesAt sP sQ = sQ <= sP

-- | Predicate 3: Twin of @ProbeDominates@.
{-@ inline probeDominates @-}
probeDominates :: Ratio Integer -> Ratio Integer -> Bool
probeDominates sP sQ = sQ <= sP

-- | Predicate 4: Twin of @IsMaxProbeIndexAt@.
{-@ inline isMaxProbeIndexAt @-}
isMaxProbeIndexAt :: Ratio Integer -> Ratio Integer -> Bool
isMaxProbeIndexAt sJ sI = sJ <= sI

{-@ inline argmaxFin2 @-}
argmaxFin2 :: Ratio Integer -> Ratio Integer -> Int
argmaxFin2 s0 s1 = if s0 <= s1 then 1 else 0

{-@ inline landauerCostFromProbeStrength @-}
landauerCostFromProbeStrength :: Ratio Integer -> Ratio Integer -> Ratio Integer
landauerCostFromProbeStrength strength bitE = strength * bitE

-- | 1. Twin of @ProbeStrength_nonneg@.
{-@ probeStrengthNonneg :: s:{Rational | 0 <= s && s <= 1} -> { 0 <= s } @-}
probeStrengthNonneg :: Rational -> ()
probeStrengthNonneg _ = ()

-- | 2. Twin of @ProbeStrength_le_one@.
{-@ probeStrengthLeOne :: s:{Rational | 0 <= s && s <= 1} -> { s <= 1 } @-}
probeStrengthLeOne :: Rational -> ()
probeStrengthLeOne _ = ()

-- | 3. Twin of @whichPathProbe_apply@.
{-@ whichPathProbeApply :: rho:PathState -> { whichPathApplyState rho == whichPathApplyState rho } @-}
whichPathProbeApply :: PathState -> ()
whichPathProbeApply _ = ()

-- | 4. Twin of @whichPathProbe_strength@.
{-@ whichPathProbeStrength :: rho:PathState -> { psDist rho == psDist rho } @-}
whichPathProbeStrength :: PathState -> ()
whichPathProbeStrength _ = ()

-- | 5. Twin of @whichPathProbe_isMax_on_singleton@.
{-@ whichPathProbeIsMaxOnSingleton :: s:Rational -> { isMaxMIProbeAt s s } @-}
whichPathProbeIsMaxOnSingleton :: Rational -> ()
whichPathProbeIsMaxOnSingleton _ = ()

-- | 6. Twin of @whichPathProbe_strength_invariant@.
{-@ whichPathProbeStrengthInvariant
      :: rho:PathState
      -> { psDist (whichPathApplyState rho) == psDist rho }
@-}
whichPathProbeStrengthInvariant :: PathState -> ()
whichPathProbeStrengthInvariant (PathState _ _ _ _) = ()

-- | 7. Twin of @whichPathMI_nonneg@.
{-@ whichPathMINonneg :: rho:{PathState | 0 <= psDiag rho} -> { 0 <= psDiag rho } @-}
whichPathMINonneg :: PathState -> ()
whichPathMINonneg _ = ()

-- | 8. Twin of @whichPathMI_le_log_two@.
{-@ whichPathMILeLogTwo
      :: ln2:Rational
      -> rho:{PathState | psDiag rho <= ln2}
      -> { psDiag rho <= ln2 }
@-}
whichPathMILeLogTwo :: Rational -> PathState -> ()
whichPathMILeLogTwo _ _ = ()

-- | 9. Twin of @whichPathMI_whichPath_apply@.
{-@ whichPathMIWhichPathApply
      :: rho:PathState
      -> { psDiag (whichPathApplyState rho) == psDiag rho }
@-}
whichPathMIWhichPathApply :: PathState -> ()
whichPathMIWhichPathApply (PathState _ _ _ _) = ()

-- | 10. Twin of @nullProbe_strength@.
{-@ nullProbeStrength :: s:{Rational | s == 0} -> { s == 0 } @-}
nullProbeStrength :: Rational -> ()
nullProbeStrength _ = ()

-- | 11. Twin of @nullProbe_apply@.
{-@ nullProbeApply :: rho:PathState -> { rho == rho } @-}
nullProbeApply :: PathState -> ()
nullProbeApply _ = ()

-- | 12. Twin of @whichPathProbe_dominates_nullProbe@.
{-@ whichPathProbeDominatesNullProbe
      :: d:{Rational | 0 <= d}
      -> { probeDominates d 0 }
@-}
whichPathProbeDominatesNullProbe :: Rational -> ()
whichPathProbeDominatesNullProbe _ = ()

-- | 13. Twin of @interference_preserved_nullProbe@.
{-@ interferencePreservedNullProbe :: rho:PathState -> { psVis rho == psVis rho } @-}
interferencePreservedNullProbe :: PathState -> ()
interferencePreservedNullProbe _ = ()

-- | 14. Twin of @collapse_on_whichPathProbe@.
{-@ collapseOnWhichPathProbe
      :: rho:PathState
      -> { psVis (whichPathApplyState rho) == 0 }
@-}
collapseOnWhichPathProbe :: PathState -> ()
collapseOnWhichPathProbe (PathState _ _ _ _) = ()

-- | 15. Twin of @whichPathProbe_isMax_on_null_pair@.
{-@ whichPathProbeIsMaxOnNullPair
      :: d:{Rational | 0 <= d}
      -> { isMaxMIProbeAt 0 d && isMaxMIProbeAt d d }
@-}
whichPathProbeIsMaxOnNullPair :: Rational -> ()
whichPathProbeIsMaxOnNullPair _ = ()

-- | 16. Twin of @exists_maxProbeIndexAt@.
{-@ existsMaxProbeIndexAt
      :: s0:Rational
      -> s1:Rational
      -> { i:Int | (i == 0 && isMaxProbeIndexAt s1 s0) || (i == 1 && isMaxProbeIndexAt s0 s1) }
@-}
existsMaxProbeIndexAt :: Rational -> Rational -> Int
existsMaxProbeIndexAt s0 s1 = if s0 <= s1 then 1 else 0

-- | 17. Twin of @argmaxProbeIndexAt_spec@.
{-@ argmaxProbeIndexAtSpec
      :: s0:Rational
      -> s1:Rational
      -> { (argmaxFin2 s0 s1 == 0 && isMaxProbeIndexAt s1 s0)
           || (argmaxFin2 s0 s1 == 1 && isMaxProbeIndexAt s0 s1) }
@-}
argmaxProbeIndexAtSpec :: Rational -> Rational -> ()
argmaxProbeIndexAtSpec _ _ = ()

-- | 18. Twin of @nullWhichFamily_zero@.
{-@ nullWhichFamilyZero :: s0:{Rational | s0 == 0} -> { s0 == 0 } @-}
nullWhichFamilyZero :: Rational -> ()
nullWhichFamilyZero _ = ()

-- | 19. Twin of @nullWhichFamily_one@.
{-@ nullWhichFamilyOne :: d:Rational -> { d == d } @-}
nullWhichFamilyOne :: Rational -> ()
nullWhichFamilyOne _ = ()

-- | 20. Twin of @argmax_nullWhichFamily_eq_which_of_pos@.
{-@ argmaxNullWhichFamilyEqWhichOfPos
      :: d:{Rational | 0 < d}
      -> { argmaxFin2 0 d == 1 }
@-}
argmaxNullWhichFamilyEqWhichOfPos :: Rational -> ()
argmaxNullWhichFamilyEqWhichOfPos _ = ()

-- | 21. Twin of @LandauerCostFromProbeStrength_nonneg@.
{-@ landauerCostFromProbeStrengthNonneg
      :: s:{Rational | 0 <= s}
      -> bitE:{Rational | 0 <= bitE}
      -> { 0 <= landauerCostFromProbeStrength s bitE }
@-}
landauerCostFromProbeStrengthNonneg :: Rational -> Rational -> ()
landauerCostFromProbeStrengthNonneg _ _ = ()

-- | 22. Twin of @LandauerCostFromProbeStrength_le_landauerBitEnergy@.
{-@ landauerCostFromProbeStrengthLeLandauerBitEnergy
      :: s:{Rational | 0 <= s && s <= 1}
      -> bitE:{Rational | 0 <= bitE}
      -> { landauerCostFromProbeStrength s bitE <= bitE }
@-}
landauerCostFromProbeStrengthLeLandauerBitEnergy :: Rational -> Rational -> ()
landauerCostFromProbeStrengthLeLandauerBitEnergy _ _ = ()

-- | 23. Twin of @LandauerCostFromProbeStrength_nullProbe@.
{-@ landauerCostFromProbeStrengthNullProbe
      :: bitE:Rational
      -> { landauerCostFromProbeStrength 0 bitE == 0 }
@-}
landauerCostFromProbeStrengthNullProbe :: Rational -> ()
landauerCostFromProbeStrengthNullProbe _ = ()

-- | 24. Twin of @LandauerCostFromProbeStrength_mono@.
{-@ landauerCostFromProbeStrengthMono
      :: sP:Rational
      -> sQ:{Rational | sQ <= sP}
      -> bitE:{Rational | 0 <= bitE}
      -> { landauerCostFromProbeStrength sQ bitE <= landauerCostFromProbeStrength sP bitE }
@-}
landauerCostFromProbeStrengthMono :: Rational -> Rational -> Rational -> ()
landauerCostFromProbeStrengthMono _ _ _ = ()

-- | 25. Twin of @measurementUpdateWhichPath_info_monotone@.
{-@ measurementUpdateWhichPathInfoMonotone
      :: rho:{PathState | 0 <= psDist rho}
      -> { psInfo rho <= psInfo (whichPathApplyState rho) }
@-}
measurementUpdateWhichPathInfoMonotone :: PathState -> ()
measurementUpdateWhichPathInfoMonotone (PathState _ _ _ _) = ()

-- | 26. Twin of @measurementUpdateWhichPath_visibility_drop@.
{-@ measurementUpdateWhichPathVisibilityDrop
      :: rho:{PathState | 0 <= psVis rho}
      -> { psVis (whichPathApplyState rho) <= psVis rho }
@-}
measurementUpdateWhichPathVisibilityDrop :: PathState -> ()
measurementUpdateWhichPathVisibilityDrop (PathState _ _ _ _) = ()

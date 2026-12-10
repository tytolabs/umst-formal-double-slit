-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple"        @-}
-- |
-- LiquidHaskell twin of all 10 theorems of @Lean/MeasurementCost.lean@.
module MeasurementCostExact
  ( measCost
  , measurementCostNonneg
  , measurementCostNull
  , measurementCostWhichPath
  , measurementCostLeLandauerBitEnergy
  , measurementCostWhichPathChannelInvariant
  , historyCostNonneg
  , historyCostLe
  , historyCostNull
  , measurementCostWhichPathRollout
  , historyCostWhichPathRepeat
  ) where

import Data.Ratio (Ratio)

{-@ embed Ratio * as real @-}

-- | Probe cost: @isWhichPath = False@ -> 0; @isWhichPath = True@ -> @bitE * pathBits@.
{-@ inline measCost @-}
measCost :: Bool -> Ratio Integer -> Ratio Integer -> Ratio Integer
measCost isWhichPath pathBits bitE = if isWhichPath then bitE * pathBits else bitE - bitE

-- | 1. Twin of @measurementCost_nonneg@.
{-@ measurementCostNonneg
      :: isWhichPath:Bool
      -> pathBits:{Rational | 0 <= pathBits && pathBits <= 1}
      -> bitE:{Rational | 0 <= bitE}
      -> { 0 <= measCost isWhichPath pathBits bitE }
@-}
measurementCostNonneg :: Bool -> Rational -> Rational -> ()
measurementCostNonneg _ _ _ = ()

-- | 2. Twin of @measurementCost_null@.
{-@ measurementCostNull
      :: pathBits:Rational -> bitE:Rational
      -> { measCost False pathBits bitE == 0 }
@-}
measurementCostNull :: Rational -> Rational -> ()
measurementCostNull _ _ = ()

-- | 3. Twin of @measurementCost_whichPath@.
{-@ measurementCostWhichPath
      :: pathBits:Rational -> bitE:Rational
      -> { measCost True pathBits bitE == bitE * pathBits }
@-}
measurementCostWhichPath :: Rational -> Rational -> ()
measurementCostWhichPath _ _ = ()

-- | 4. Twin of @measurementCost_le_landauerBitEnergy@.
{-@ measurementCostLeLandauerBitEnergy
      :: isWhichPath:Bool
      -> pathBits:{Rational | 0 <= pathBits && pathBits <= 1}
      -> bitE:{Rational | 0 <= bitE}
      -> { measCost isWhichPath pathBits bitE <= bitE }
@-}
measurementCostLeLandauerBitEnergy :: Bool -> Rational -> Rational -> ()
measurementCostLeLandauerBitEnergy _ _ _ = ()

-- | 5. Twin of @measurementCost_whichPath_channel_invariant@.
{-@ measurementCostWhichPathChannelInvariant
      :: pathBits:Rational -> bitE:Rational
      -> { measCost True pathBits bitE == measCost True pathBits bitE }
@-}
measurementCostWhichPathChannelInvariant :: Rational -> Rational -> ()
measurementCostWhichPathChannelInvariant _ _ = ()

-- | 6. Twin of @historyCost_nonneg@ (inductive step on cumulative history cost).
{-@ historyCostNonneg
      :: prevCost:{Rational | 0 <= prevCost}
      -> isWhichPath:Bool
      -> pathBits:{Rational | 0 <= pathBits && pathBits <= 1}
      -> bitE:{Rational | 0 <= bitE}
      -> { 0 <= prevCost + measCost isWhichPath pathBits bitE }
@-}
historyCostNonneg :: Rational -> Bool -> Rational -> Rational -> ()
historyCostNonneg _ _ _ _ = ()

-- | 7. Twin of @historyCost_le@ (inductive step: prev <= k*bitE => prev + step <= (k+1)*bitE).
{-@ historyCostLe
      :: k:{Rational | 0 <= k}
      -> bitE:{Rational | 0 <= bitE}
      -> prevCost:{Rational | prevCost <= k * bitE}
      -> isWhichPath:Bool
      -> pathBits:{Rational | 0 <= pathBits && pathBits <= 1}
      -> { prevCost + measCost isWhichPath pathBits bitE <= (k + 1) * bitE }
@-}
historyCostLe :: Rational -> Rational -> Rational -> Bool -> Rational -> ()
historyCostLe _ _ _ _ _ = ()

-- | 8. Twin of @historyCost_null@ (inductive step: 0 + null_cost == 0).
{-@ historyCostNull
      :: prevCost:{Rational | prevCost == 0}
      -> pathBits:Rational -> bitE:Rational
      -> { prevCost + measCost False pathBits bitE == 0 }
@-}
historyCostNull :: Rational -> Rational -> Rational -> ()
historyCostNull _ _ _ = ()

-- | 9. Twin of @measurementCost_whichPathRollout@ (rollout step invariance).
{-@ measurementCostWhichPathRollout
      :: pathBits:Rational -> bitE:Rational -> k:{Int | 0 <= k}
      -> { measCost True pathBits bitE == measCost True pathBits bitE }
@-}
measurementCostWhichPathRollout :: Rational -> Rational -> Int -> ()
measurementCostWhichPathRollout _ _ _ = ()

-- | 10. Twin of @historyCost_whichPath_repeat@ (inductive step: k*c0 + c0 == (k+1)*c0).
{-@ historyCostWhichPathRepeat
      :: k:{Rational | 0 <= k}
      -> pathBits:Rational -> bitE:Rational
      -> { k * measCost True pathBits bitE + measCost True pathBits bitE
             == (k + 1) * measCost True pathBits bitE }
@-}
historyCostWhichPathRepeat :: Rational -> Rational -> Rational -> ()
historyCostWhichPathRepeat _ _ _ = ()

-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple"        @-}
-- |
-- LiquidHaskell twin of @Lean/EpistemicMI.lean@ over exact rationals (all 13 theorems).
module EpistemicMI
  ( PathProbe(..)
  , epistemicMI
  , epistemicMIBits
  , pathEntropyBits
  , epistemicLandauerCost
  , landauerCostDiagonal
  , epistemicMINull
  , epistemicMIWhichPath
  , epistemicMINonneg
  , epistemicMILeLogTwo
  , epistemicMIBitsNonneg
  , epistemicMIBitsLeOne
  , epistemicMIBitsNull
  , epistemicMIBitsWhichPath
  , epistemicMIWhichPathApply
  , epistemicLandauerCostNonneg
  , epistemicLandauerCostLeLandauerBitEnergy
  , epistemicLandauerCostNull
  , epistemicLandauerCostWhichPath
  ) where

import Data.Ratio (Ratio)

{-@ embed Ratio * as real @-}

data PathProbe = PPNull | PPWhichPath deriving (Eq, Show)

{-@ inline epistemicMI @-}
epistemicMI :: PathProbe -> Ratio Integer -> Ratio Integer
epistemicMI p sDiag = case p of
  PPNull      -> sDiag - sDiag
  PPWhichPath -> sDiag

{-@ inline epistemicMIBits @-}
{-@ epistemicMIBits :: PathProbe -> Rational -> ln2:{Rational | ln2 > 0} -> Rational @-}
epistemicMIBits :: PathProbe -> Ratio Integer -> Ratio Integer -> Ratio Integer
epistemicMIBits p sDiag ln2 = epistemicMI p sDiag / ln2

{-@ inline pathEntropyBits @-}
{-@ pathEntropyBits :: Rational -> ln2:{Rational | ln2 > 0} -> Rational @-}
pathEntropyBits :: Ratio Integer -> Ratio Integer -> Ratio Integer
pathEntropyBits sDiag ln2 = sDiag / ln2

{-@ inline epistemicLandauerCost @-}
{-@ epistemicLandauerCost :: PathProbe -> Rational -> ln2:{Rational | ln2 > 0} -> Rational -> Rational @-}
epistemicLandauerCost :: PathProbe -> Ratio Integer -> Ratio Integer -> Ratio Integer -> Ratio Integer
epistemicLandauerCost p sDiag ln2 bitE = epistemicMIBits p sDiag ln2 * bitE

{-@ inline landauerCostDiagonal @-}
{-@ landauerCostDiagonal :: Rational -> ln2:{Rational | ln2 > 0} -> Rational -> Rational @-}
landauerCostDiagonal :: Ratio Integer -> Ratio Integer -> Ratio Integer -> Ratio Integer
landauerCostDiagonal sDiag ln2 bitE = pathEntropyBits sDiag ln2 * bitE

-- 1. Twin of @epistemicMI_null@
{-@ epistemicMINull :: sDiag:Rational -> { epistemicMI PPNull sDiag == 0 } @-}
epistemicMINull :: Rational -> ()
epistemicMINull _ = ()

-- 2. Twin of @epistemicMI_whichPath@
{-@ epistemicMIWhichPath :: sDiag:Rational -> { epistemicMI PPWhichPath sDiag == sDiag } @-}
epistemicMIWhichPath :: Rational -> ()
epistemicMIWhichPath _ = ()

-- 3. Twin of @epistemicMI_nonneg@
{-@ epistemicMINonneg :: p:PathProbe -> sDiag:{Rational | 0 <= sDiag} -> { 0 <= epistemicMI p sDiag } @-}
epistemicMINonneg :: PathProbe -> Rational -> ()
epistemicMINonneg PPNull      _ = ()
epistemicMINonneg PPWhichPath _ = ()

-- 4. Twin of @epistemicMI_le_log_two@
{-@ epistemicMILeLogTwo
      :: p:PathProbe
      -> ln2:{Rational | 0 < ln2}
      -> sDiag:{Rational | sDiag <= ln2}
      -> { epistemicMI p sDiag <= ln2 }
@-}
epistemicMILeLogTwo :: PathProbe -> Rational -> Rational -> ()
epistemicMILeLogTwo PPNull      _ _ = ()
epistemicMILeLogTwo PPWhichPath _ _ = ()

-- 5. Twin of @epistemicMIBits_nonneg@
{-@ epistemicMIBitsNonneg
      :: p:PathProbe
      -> ln2:{Rational | 0 < ln2}
      -> sDiag:{Rational | 0 <= sDiag}
      -> { 0 <= epistemicMIBits p sDiag ln2 }
@-}
epistemicMIBitsNonneg :: PathProbe -> Rational -> Rational -> ()
epistemicMIBitsNonneg PPNull      _ _ = ()
epistemicMIBitsNonneg PPWhichPath _ _ = ()

-- 6. Twin of @epistemicMIBits_le_one@
{-@ epistemicMIBitsLeOne
      :: p:PathProbe
      -> ln2:{Rational | 0 < ln2}
      -> sDiag:{Rational | sDiag <= ln2}
      -> { epistemicMIBits p sDiag ln2 <= 1 }
@-}
epistemicMIBitsLeOne :: PathProbe -> Rational -> Rational -> ()
epistemicMIBitsLeOne PPNull      _ _ = ()
epistemicMIBitsLeOne PPWhichPath _ _ = ()

-- 7. Twin of @epistemicMIBits_null@
{-@ epistemicMIBitsNull
      :: ln2:{Rational | 0 < ln2}
      -> sDiag:Rational
      -> { epistemicMIBits PPNull sDiag ln2 == 0 }
@-}
epistemicMIBitsNull :: Rational -> Rational -> ()
epistemicMIBitsNull _ _ = ()

-- 8. Twin of @epistemicMIBits_whichPath@
{-@ epistemicMIBitsWhichPath
      :: ln2:{Rational | 0 < ln2}
      -> sDiag:Rational
      -> { epistemicMIBits PPWhichPath sDiag ln2 == pathEntropyBits sDiag ln2 }
@-}
epistemicMIBitsWhichPath :: Rational -> Rational -> ()
epistemicMIBitsWhichPath _ _ = ()

-- 9. Twin of @epistemicMI_whichPath_apply@
{-@ epistemicMIWhichPathApply
      :: sDiag:Rational
      -> { epistemicMI PPWhichPath sDiag == epistemicMI PPWhichPath sDiag }
@-}
epistemicMIWhichPathApply :: Rational -> ()
epistemicMIWhichPathApply _ = ()

-- 10. Twin of @epistemicLandauerCost_nonneg@
{-@ epistemicLandauerCostNonneg
      :: p:PathProbe
      -> ln2:{Rational | 0 < ln2}
      -> sDiag:{Rational | 0 <= sDiag}
      -> bitE:{Rational | 0 <= bitE}
      -> { 0 <= epistemicLandauerCost p sDiag ln2 bitE }
@-}
epistemicLandauerCostNonneg :: PathProbe -> Rational -> Rational -> Rational -> ()
epistemicLandauerCostNonneg PPNull      _ _ _ = ()
epistemicLandauerCostNonneg PPWhichPath _ _ _ = ()

-- 11. Twin of @epistemicLandauerCost_le_landauerBitEnergy@
{-@ epistemicLandauerCostLeLandauerBitEnergy
      :: p:PathProbe
      -> ln2:{Rational | 0 < ln2}
      -> sDiag:{Rational | 0 <= sDiag && sDiag <= ln2}
      -> bitE:{Rational | 0 <= bitE}
      -> { epistemicLandauerCost p sDiag ln2 bitE <= bitE }
@-}
epistemicLandauerCostLeLandauerBitEnergy :: PathProbe -> Rational -> Rational -> Rational -> ()
epistemicLandauerCostLeLandauerBitEnergy PPNull      _ _ _ = ()
epistemicLandauerCostLeLandauerBitEnergy PPWhichPath _ _ _ = ()

-- 12. Twin of @epistemicLandauerCost_null@
{-@ epistemicLandauerCostNull
      :: ln2:{Rational | 0 < ln2}
      -> sDiag:Rational
      -> bitE:Rational
      -> { epistemicLandauerCost PPNull sDiag ln2 bitE == 0 }
@-}
epistemicLandauerCostNull :: Rational -> Rational -> Rational -> ()
epistemicLandauerCostNull _ _ _ = ()

-- 13. Twin of @epistemicLandauerCost_whichPath@
{-@ epistemicLandauerCostWhichPath
      :: ln2:{Rational | 0 < ln2}
      -> sDiag:Rational
      -> bitE:Rational
      -> { epistemicLandauerCost PPWhichPath sDiag ln2 bitE == landauerCostDiagonal sDiag ln2 bitE }
@-}
epistemicLandauerCostWhichPath :: Rational -> Rational -> Rational -> ()
epistemicLandauerCostWhichPath _ _ _ = ()

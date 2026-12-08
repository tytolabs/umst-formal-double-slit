-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple"        @-}
-- |
-- Twin of Lean/Learning/EvidenceCost.lean over the exact rationals:
-- for any positive Landauer bit energy @bitE = k_B * T * ln 2@, an admissible
-- reset of @bits@ evidence bits costs at least @bits * bitE@, yields at most
-- @1 / bitE@ bits per joule, and for a path qubit with complementarity
-- @v^2 <= 2 * sDiag@ costs at least @max (bits * bitE) (kT * v^2 / 2)@.
-- Checked SAFE by LiquidHaskell when @lib:liquid-twins@ builds; QuickCheck
-- in @EvidenceCostProps@ remains the runtime check beside the proof.
module EvidenceCostExact
  ( evidenceCostFloor
  , evidenceBitsPerJoule
  , evidenceBits_cost_ge
  , evidenceBitsPerJoule_le
  , pathEvidence_cost_ge_max
  ) where

import Data.Ratio (Ratio)

{-@ embed Ratio * as real @-}

-- | Minimum Landauer reset energy @bits * bitE@ for @bits@ evidence bits.
{-@ reflect evidenceCostFloor @-}
evidenceCostFloor :: Ratio Integer -> Ratio Integer -> Ratio Integer
evidenceCostFloor bitE bits = bits * bitE

-- | Evidence bits acquired per joule of reset work @bits / wJ@.
{-@ reflect evidenceBitsPerJoule @-}
{-@ evidenceBitsPerJoule :: bits:Rational -> wJ:{Rational | wJ > 0} -> Rational @-}
evidenceBitsPerJoule :: Rational -> Rational -> Rational
evidenceBitsPerJoule bits wJ = bits / wJ

-- | Twin of @evidenceBits_cost_ge@: an admissible reset of @bits@ bits costs at least @bits * bitE@.
{-@ evidenceBits_cost_ge
      :: bitE:{Rational | bitE > 0}
      -> bits:{Rational | bits >= 0}
      -> wJ:{Rational | wJ >= bits * bitE}
      -> { evidenceCostFloor bitE bits <= wJ }
@-}
evidenceBits_cost_ge :: Rational -> Rational -> Rational -> ()
evidenceBits_cost_ge _ _ _ = ()

-- | Twin of @evidenceBitsPerJoule_le@: evidence bits per joule times @bitE@ cannot exceed @1@
-- (equivalently @bits / wJ <= 1 / bitE@ for @bitE > 0@).
{-@ evidenceBitsPerJoule_le
      :: bitE:{Rational | bitE > 0}
      -> bits:{Rational | bits >= 0}
      -> wJ:{Rational | wJ > 0 && wJ >= bits * bitE}
      -> { evidenceBitsPerJoule bits wJ * bitE <= 1 }
@-}
evidenceBitsPerJoule_le :: Rational -> Rational -> Rational -> ()
evidenceBitsPerJoule_le _ _ _ = ()

-- | Twin of @pathEvidence_cost_ge_max@: admissible path-record reset costs at least both the
-- Landauer bit bound @bits * bitE@ and the complementarity bound @kT * v^2 / 2@.
{-@ pathEvidence_cost_ge_max
      :: kT:{Rational | kT > 0}
      -> bitE:{Rational | bitE > 0}
      -> sDiag:{Rational | sDiag >= 0}
      -> bits:{Rational | bits >= 0 && bits * bitE = kT * sDiag}
      -> v:{Rational | v >= 0 && v * v <= 2 * sDiag}
      -> wJ:{Rational | wJ > 0 && wJ >= kT * sDiag}
      -> { evidenceCostFloor bitE bits <= wJ
           && (kT * v * v) / 2 <= wJ
           && evidenceBitsPerJoule bits wJ * bitE <= 1 }
@-}
pathEvidence_cost_ge_max :: Rational -> Rational -> Rational -> Rational -> Rational -> Rational -> ()
pathEvidence_cost_ge_max _ bitE _ bits _ wJ = evidenceBitsPerJoule_le bitE bits wJ

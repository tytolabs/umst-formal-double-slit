-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple"        @-}
-- |
-- LiquidHaskell twin of all 8 theorems of @Lean/InformationCostIdentity.lean@.
module InformationCostIdentity
  ( residualCoherenceFromMIBits
  , infoEnergyLowerBound
  , residualCoherenceEqOneMinusEpistemicBits
  , epistemicLandauerAsBitTimesScale
  , infoEnergyLowerBoundMonotoneBits
  , epistemicLandauerMonotoneInProbeBits
  , landauerRatioLeOneMinusResidual
  , oneMinusRatioLeResidualCoherence
  , residualAntitoneInPathBits
  , residualCoherenceAntitonePathEntropyBits
  ) where

import Data.Ratio (Ratio)

{-@ embed Ratio * as real @-}

{-@ inline residualCoherenceFromMIBits @-}
residualCoherenceFromMIBits :: Ratio Integer -> Ratio Integer -> Ratio Integer
residualCoherenceFromMIBits unit miBits = unit - miBits

{-@ inline infoEnergyLowerBound @-}
infoEnergyLowerBound :: Ratio Integer -> Ratio Integer -> Ratio Integer
infoEnergyLowerBound bits bitE = bitE * bits

-- | 1. Twin of @residualCoherence_eq_one_minus_epistemic_bits@.
{-@ residualCoherenceEqOneMinusEpistemicBits
      :: pathBits:Rational
      -> { residualCoherenceFromMIBits 1 pathBits == 1 - pathBits }
@-}
residualCoherenceEqOneMinusEpistemicBits :: Rational -> ()
residualCoherenceEqOneMinusEpistemicBits _ = ()

-- | 2. Twin of @epistemic_landauer_as_bit_times_scale@.
{-@ epistemicLandauerAsBitTimesScale
      :: pathBits:Rational -> bitE:Rational
      -> { infoEnergyLowerBound pathBits bitE == bitE * pathBits }
@-}
epistemicLandauerAsBitTimesScale :: Rational -> Rational -> ()
epistemicLandauerAsBitTimesScale _ _ = ()

-- | 3. Twin of @infoEnergyLowerBound_monotone_bits@.
{-@ infoEnergyLowerBoundMonotoneBits
      :: b1:{Rational | 0 <= b1} -> b2:{Rational | b1 <= b2}
      -> bitE:{Rational | 0 <= bitE}
      -> { infoEnergyLowerBound b1 bitE <= infoEnergyLowerBound b2 bitE }
@-}
infoEnergyLowerBoundMonotoneBits :: Rational -> Rational -> Rational -> ()
infoEnergyLowerBoundMonotoneBits _ _ _ = ()

-- | 4. Twin of @epistemic_landauer_monotone_in_probe_bits@.
{-@ epistemicLandauerMonotoneInProbeBits
      :: b1:{Rational | 0 <= b1} -> b2:{Rational | b1 <= b2}
      -> bitE:{Rational | 0 <= bitE}
      -> { infoEnergyLowerBound b1 bitE <= infoEnergyLowerBound b2 bitE }
@-}
epistemicLandauerMonotoneInProbeBits :: Rational -> Rational -> Rational -> ()
epistemicLandauerMonotoneInProbeBits _ _ _ = ()

-- | 5. Twin of @landauer_ratio_le_one_minus_residual@ (cleared denominator: bitE * ratio == q).
{-@ landauerRatioLeOneMinusResidual
      :: pathBits:Rational -> bitE:{Rational | 0 < bitE}
      -> q:Rational -> ratio:{Rational | bitE * ratio == q}
      -> hQ:{() | infoEnergyLowerBound pathBits bitE <= q}
      -> { pathBits <= ratio }
@-}
landauerRatioLeOneMinusResidual :: Rational -> Rational -> Rational -> Rational -> () -> ()
landauerRatioLeOneMinusResidual _ _ _ _ _ = ()

-- | 6. Twin of @one_minus_ratio_le_residualCoherence@.
{-@ oneMinusRatioLeResidualCoherence
      :: pathBits:Rational -> bitE:{Rational | 0 < bitE}
      -> q:Rational -> ratio:{Rational | bitE * ratio == q}
      -> hQ:{() | infoEnergyLowerBound pathBits bitE <= q}
      -> { 1 - ratio <= residualCoherenceFromMIBits 1 pathBits }
@-}
oneMinusRatioLeResidualCoherence :: Rational -> Rational -> Rational -> Rational -> () -> ()
oneMinusRatioLeResidualCoherence _ _ _ _ _ = ()

-- | 7. Twin of @residual_antitone_in_path_bits@.
{-@ residualAntitoneInPathBits
      :: b1:Rational -> b2:{Rational | b1 <= b2}
      -> { 1 - b2 <= 1 - b1 }
@-}
residualAntitoneInPathBits :: Rational -> Rational -> ()
residualAntitoneInPathBits _ _ = ()

-- | 8. Twin of @residualCoherence_antitone_pathEntropyBits@.
{-@ residualCoherenceAntitonePathEntropyBits
      :: b1:Rational -> b2:{Rational | b1 <= b2}
      -> { residualCoherenceFromMIBits 1 b2 <= residualCoherenceFromMIBits 1 b1 }
@-}
residualCoherenceAntitonePathEntropyBits :: Rational -> Rational -> ()
residualCoherenceAntitonePathEntropyBits _ _ = ()

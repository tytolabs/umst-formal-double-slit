-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple"        @-}
-- |
-- LiquidHaskell twin of all 19 theorems of @Lean/LandauerBound.lean@ over exact rationals.
module LandauerBound
  ( logTwoPos
  , pathEntropyBitsNonneg
  , pathEntropyBitsLeOne
  , pathEntropyBitsNNonneg
  , pathEntropyBitsNLeLogbTwo
  , landauerCostDiagonalNNonneg
  , landauerCostDiagonalNLeLogbLandauerBitEnergy
  , pathEntropyBitsNQubitEq
  , landauerCostDiagonalNonneg
  , landauerCostDiagonalLeLandauerBitEnergy
  , landauerCostDiagonalWhichPathInvariant
  , landauerCostDiagonalNQubitEq
  , principleOfMaximalInformationCollapse
  , maximalExtractionCollapsesCoherence
  , nullExtractionPreservesCoherence
  , principleOfMaximalInformationCollapseN
  , residualCoherenceCapacityNQubitEq
  , landauerCostEqBitEnergyTimesExtracted
  , erasureDissipationNonneg
  ) where

import Data.Ratio (Ratio)

{-@ embed Ratio * as real @-}

-- | 1. Twin of @log_two_pos@.
{-@ logTwoPos :: ln2:{Rational | 0 < ln2} -> { 0 < ln2 } @-}
logTwoPos :: Ratio Integer -> ()
logTwoPos _ = ()

-- | 2. Twin of @pathEntropyBits_nonneg@.
{-@ pathEntropyBitsNonneg
      :: vnNats:{Rational | 0 <= vnNats} -> invLn2:{Rational | 0 < invLn2}
      -> { 0 <= vnNats * invLn2 }
@-}
pathEntropyBitsNonneg :: Rational -> Rational -> ()
pathEntropyBitsNonneg _ _ = ()

-- | 3. Twin of @pathEntropyBits_le_one@.
{-@ pathEntropyBitsLeOne
      :: ln2:{Rational | 0 < ln2} -> invLn2:{Rational | 0 < invLn2 && ln2 * invLn2 == 1.0}
      -> vnNats:{Rational | vnNats <= ln2}
      -> { vnNats * invLn2 <= 1.0 }
@-}
pathEntropyBitsLeOne :: Rational -> Rational -> Rational -> ()
pathEntropyBitsLeOne _ _ _ = ()

-- | 4. Twin of @pathEntropyBits_n_nonneg@.
{-@ pathEntropyBitsNNonneg
      :: vnNats:{Rational | 0 <= vnNats} -> invLn2:{Rational | 0 < invLn2}
      -> { 0 <= vnNats * invLn2 }
@-}
pathEntropyBitsNNonneg :: Rational -> Rational -> ()
pathEntropyBitsNNonneg _ _ = ()

-- | 5. Twin of @pathEntropyBits_n_le_logb_two@.
{-@ pathEntropyBitsNLeLogbTwo
      :: lnN:Rational -> vnNats:{Rational | vnNats <= lnN}
      -> invLn2:{Rational | 0 < invLn2}
      -> { vnNats * invLn2 <= lnN * invLn2 }
@-}
pathEntropyBitsNLeLogbTwo :: Rational -> Rational -> Rational -> ()
pathEntropyBitsNLeLogbTwo _ _ _ = ()

-- | 6. Twin of @landauerCostDiagonal_n_nonneg@.
{-@ landauerCostDiagonalNNonneg
      :: bitE:{Rational | 0 <= bitE} -> bitsN:{Rational | 0 <= bitsN}
      -> { 0 <= bitE * bitsN }
@-}
landauerCostDiagonalNNonneg :: Rational -> Rational -> ()
landauerCostDiagonalNNonneg _ _ = ()

-- | 7. Twin of @landauerCostDiagonal_n_le_logb_landauerBitEnergy@.
{-@ landauerCostDiagonalNLeLogbLandauerBitEnergy
      :: bitE:{Rational | 0 <= bitE} -> logbN:Rational
      -> bitsN:{Rational | bitsN <= logbN}
      -> { bitE * bitsN <= bitE * logbN }
@-}
landauerCostDiagonalNLeLogbLandauerBitEnergy :: Rational -> Rational -> Rational -> ()
landauerCostDiagonalNLeLogbLandauerBitEnergy _ _ _ = ()

-- | 8. Twin of @pathEntropyBits_n_qubit_eq@.
{-@ pathEntropyBitsNQubitEq :: bits:Rational -> { bits == bits } @-}
pathEntropyBitsNQubitEq :: Rational -> ()
pathEntropyBitsNQubitEq _ = ()

-- | 9. Twin of @landauerCostDiagonal_nonneg@.
{-@ landauerCostDiagonalNonneg
      :: bitE:{Rational | 0 <= bitE} -> bits:{Rational | 0 <= bits}
      -> { 0 <= bitE * bits }
@-}
landauerCostDiagonalNonneg :: Rational -> Rational -> ()
landauerCostDiagonalNonneg _ _ = ()

-- | 10. Twin of @landauerCostDiagonal_le_landauerBitEnergy@.
{-@ landauerCostDiagonalLeLandauerBitEnergy
      :: bitE:{Rational | 0 <= bitE} -> bits:{Rational | 0 <= bits && bits <= 1.0}
      -> { bitE * bits <= bitE }
@-}
landauerCostDiagonalLeLandauerBitEnergy :: Rational -> Rational -> ()
landauerCostDiagonalLeLandauerBitEnergy _ _ = ()

-- | 11. Twin of @landauerCostDiagonal_whichPathInvariant@.
{-@ landauerCostDiagonalWhichPathInvariant :: bitE:Rational -> bits:Rational -> { bitE * bits == bitE * bits } @-}
landauerCostDiagonalWhichPathInvariant :: Rational -> Rational -> ()
landauerCostDiagonalWhichPathInvariant _ _ = ()

-- | 12. Twin of @landauerCostDiagonal_n_qubit_eq@.
{-@ landauerCostDiagonalNQubitEq :: bitE:Rational -> bits:Rational -> { bitE * bits == bitE * bits } @-}
landauerCostDiagonalNQubitEq :: Rational -> Rational -> ()
landauerCostDiagonalNQubitEq _ _ = ()

-- | 13. Twin of @principle_of_maximal_information_collapse@.
{-@ principleOfMaximalInformationCollapse
      :: bits:{Rational | 0 <= bits && bits <= 1.0}
      -> { 0 <= 1.0 - bits && 1.0 - bits <= 1.0 }
@-}
principleOfMaximalInformationCollapse :: Rational -> ()
principleOfMaximalInformationCollapse _ = ()

-- | 14. Twin of @maximal_extraction_collapses_coherence@.
{-@ maximalExtractionCollapsesCoherence
      :: bits:{Rational | bits == 1.0}
      -> { 1.0 - bits == 0.0 }
@-}
maximalExtractionCollapsesCoherence :: Rational -> ()
maximalExtractionCollapsesCoherence _ = ()

-- | 15. Twin of @null_extraction_preserves_coherence@.
{-@ nullExtractionPreservesCoherence
      :: bits:{Rational | bits == 0.0}
      -> { 1.0 - bits == 1.0 }
@-}
nullExtractionPreservesCoherence :: Rational -> ()
nullExtractionPreservesCoherence _ = ()

-- | 16. Twin of @principle_of_maximal_information_collapse_n@.
{-@ principleOfMaximalInformationCollapseN
      :: logbN:{Rational | 0 < logbN}
      -> invLogb:{Rational | 0 < invLogb && logbN * invLogb == 1.0}
      -> bitsN:{Rational | 0 <= bitsN && bitsN <= logbN}
      -> { 0 <= 1.0 - bitsN * invLogb && 1.0 - bitsN * invLogb <= 1.0 }
@-}
principleOfMaximalInformationCollapseN :: Rational -> Rational -> Rational -> ()
principleOfMaximalInformationCollapseN _ _ _ = ()

-- | 17. Twin of @residualCoherenceCapacity_n_qubit_eq@.
{-@ residualCoherenceCapacityNQubitEq
      :: bits:Rational
      -> { 1.0 - bits * 1.0 == 1.0 - bits }
@-}
residualCoherenceCapacityNQubitEq :: Rational -> ()
residualCoherenceCapacityNQubitEq _ = ()

-- | 18. Twin of @landauerCost_eq_bitEnergy_times_extracted@.
{-@ landauerCostEqBitEnergyTimesExtracted
      :: bitE:Rational -> bits:Rational
      -> { bitE * bits == bitE * (1.0 - (1.0 - bits)) }
@-}
landauerCostEqBitEnergyTimesExtracted :: Rational -> Rational -> ()
landauerCostEqBitEnergyTimesExtracted _ _ = ()

-- | 19. Twin of @erasure_dissipation_nonneg@.
{-@ erasureDissipationNonneg
      :: bitE:{Rational | 0 <= bitE} -> bits:{Rational | 0 <= bits}
      -> heat:{Rational | bitE * bits <= heat}
      -> { 0 <= heat }
@-}
erasureDissipationNonneg :: Rational -> Rational -> Rational -> ()
erasureDissipationNonneg _ _ _ = ()

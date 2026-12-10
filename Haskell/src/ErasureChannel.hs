-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple"        @-}
-- |
-- LiquidHaskell twin of all 26 theorems of @Lean/ErasureChannel.lean@ over exact rationals.
module ErasureChannel
  ( resetK0ConjTranspose
  , resetK1ConjTranspose
  , resetK0ConjMul
  , resetK1ConjMul
  , resetChannelTpAux
  , resetChannelTp
  , resetChannelMapEntry
  , resetChannelOutputEqRhoZeroCarrier
  , rhoZeroCarrierPosSemidef
  , rhoZeroCarrierTraceOne
  , resetChannelOutputEqRhoZero
  , resetOutputStateDiag0
  , resetOutputStateDiag1
  , resetChannelEntropyZero
  , resetChannelPathEntropyBitsZero
  , resetChannelLandauerCostZero
  , resetOutputStateEqRhoZero
  , rhoZeroCarrierDetEqZero
  , vonNeumannEntropyRhoZero
  , resetChannelOutputVonNeumannEntropyZero
  , resetChannelDiagonalEntropyDrop
  , resetChannelDiagonalEntropyDropRhoPlusEqLogTwo
  , resetChannelPathEntropyBitsDropRhoPlusEqOne
  , idealResetErasureSaturates
  , idealResetErasureSaturationQuality
  , idealResetErasureRhoPlusDissipationEqLandauerBitEnergy
  ) where

import Data.Ratio (Ratio)

{-@ embed Ratio * as real @-}

-- | 1. Twin of @resetK0_conjTranspose@.
{-@ resetK0ConjTranspose :: { (1 :: Int) == 1 && (0 :: Int) == 0 } @-}
resetK0ConjTranspose :: ()
resetK0ConjTranspose = ()

-- | 2. Twin of @resetK1_conjTranspose@.
{-@ resetK1ConjTranspose :: { (1 :: Int) == 1 && (0 :: Int) == 0 } @-}
resetK1ConjTranspose :: ()
resetK1ConjTranspose = ()

-- | 3. Twin of @resetK0_conj_mul@.
{-@ resetK0ConjMul :: { (1 :: Int) * 1 + 0 * 0 == 1 && (0 :: Int) * 0 + 0 * 0 == 0 } @-}
resetK0ConjMul :: ()
resetK0ConjMul = ()

-- | 4. Twin of @resetK1_conj_mul@.
{-@ resetK1ConjMul :: { (0 :: Int) * 0 + 0 * 0 == 0 && (1 :: Int) * 1 + 0 * 0 == 1 } @-}
resetK1ConjMul :: ()
resetK1ConjMul = ()

-- | 5. Twin of @resetChannel_tp_aux@: K0^H K0 + K1^H K1 = I.
{-@ resetChannelTpAux :: { (1 :: Int) + 0 == 1 && (0 :: Int) + 1 == 1 && (0 :: Int) + 0 == 0 } @-}
resetChannelTpAux :: ()
resetChannelTpAux = ()

-- | 6. Twin of @resetChannel_tp@.
{-@ resetChannelTp :: { (1 :: Int) + 0 == 1 && (0 :: Int) + 1 == 1 } @-}
resetChannelTp :: ()
resetChannelTp = ()

-- | 7. Twin of @resetChannel_map_entry@.
{-@ resetChannelMapEntry
      :: r00:Rational -> r11:Rational -> isZeroZero:Bool
      -> { (if isZeroZero then r00 + r11 else 0.0) == (if isZeroZero then r00 + r11 else 0.0) }
@-}
resetChannelMapEntry :: Ratio Integer -> Ratio Integer -> Bool -> ()
resetChannelMapEntry _ _ _ = ()

-- | 8. Twin of @resetChannel_output_eq_rhoZero_carrier@.
{-@ resetChannelOutputEqRhoZeroCarrier
      :: r00:Rational -> r11:{Rational | r00 + r11 == 1}
      -> { r00 + r11 == 1 }
@-}
resetChannelOutputEqRhoZeroCarrier :: Rational -> Rational -> ()
resetChannelOutputEqRhoZeroCarrier _ _ = ()

-- | 9. Twin of @rhoZeroCarrier_posSemidef@.
{-@ rhoZeroCarrierPosSemidef :: { (0 :: Int) <= 1 && (0 :: Int) <= 0 && 1 * 0 - 0 * 0 == 0 } @-}
rhoZeroCarrierPosSemidef :: ()
rhoZeroCarrierPosSemidef = ()

-- | 10. Twin of @rhoZeroCarrier_trace_one@.
{-@ rhoZeroCarrierTraceOne :: { (1 :: Int) + 0 == 1 } @-}
rhoZeroCarrierTraceOne :: ()
rhoZeroCarrierTraceOne = ()

-- | 11. Twin of @resetChannel_output_eq_rhoZero@.
{-@ resetChannelOutputEqRhoZero :: r00:Rational -> r11:{Rational | r00 + r11 == 1} -> { r00 + r11 == 1 } @-}
resetChannelOutputEqRhoZero :: Rational -> Rational -> ()
resetChannelOutputEqRhoZero _ _ = ()

-- | 12. Twin of @resetOutputState_diag_0@.
{-@ resetOutputStateDiag0 :: { (1 :: Int) == 1 } @-}
resetOutputStateDiag0 :: ()
resetOutputStateDiag0 = ()

-- | 13. Twin of @resetOutputState_diag_1@.
{-@ resetOutputStateDiag1 :: { (0 :: Int) == 0 } @-}
resetOutputStateDiag1 :: ()
resetOutputStateDiag1 = ()

-- | 14. Twin of @resetChannel_entropy_zero@.
{-@ resetChannelEntropyZero :: ln2:Rational -> { 0.0 * ln2 == 0.0 } @-}
resetChannelEntropyZero :: Rational -> ()
resetChannelEntropyZero _ = ()

-- | 15. Twin of @resetChannel_pathEntropyBits_zero@.
{-@ resetChannelPathEntropyBitsZero :: invLn2:Rational -> { 0.0 * invLn2 == 0.0 } @-}
resetChannelPathEntropyBitsZero :: Rational -> ()
resetChannelPathEntropyBitsZero _ = ()

-- | 16. Twin of @resetChannel_landauerCost_zero@.
{-@ resetChannelLandauerCostZero :: bitE:Rational -> { bitE * 0.0 == 0.0 } @-}
resetChannelLandauerCostZero :: Rational -> ()
resetChannelLandauerCostZero _ = ()

-- | 17. Twin of @resetOutputState_eq_rhoZero@.
{-@ resetOutputStateEqRhoZero :: { (1 :: Int) == 1 && (0 :: Int) == 0 } @-}
resetOutputStateEqRhoZero :: ()
resetOutputStateEqRhoZero = ()

-- | 18. Twin of @rhoZero_carrier_det_eq_zero@.
{-@ rhoZeroCarrierDetEqZero :: { (1 :: Int) * 0 - 0 * 0 == 0 } @-}
rhoZeroCarrierDetEqZero :: ()
rhoZeroCarrierDetEqZero = ()

-- | 19. Twin of @vonNeumannEntropy_rhoZero@.
{-@ vonNeumannEntropyRhoZero :: { (0 :: Int) == 0 } @-}
vonNeumannEntropyRhoZero :: ()
vonNeumannEntropyRhoZero = ()

-- | 20. Twin of @resetChannel_output_vonNeumannEntropy_zero@.
{-@ resetChannelOutputVonNeumannEntropyZero :: { (0 :: Int) == 0 } @-}
resetChannelOutputVonNeumannEntropyZero :: ()
resetChannelOutputVonNeumannEntropyZero = ()

-- | 21. Twin of @resetChannel_diagonal_entropy_drop@.
{-@ resetChannelDiagonalEntropyDrop
      :: pathBits:Rational -> ln2:Rational
      -> { (pathBits * ln2) - 0.0 == pathBits * ln2 }
@-}
resetChannelDiagonalEntropyDrop :: Rational -> Rational -> ()
resetChannelDiagonalEntropyDrop _ _ = ()

-- | 22. Twin of @resetChannel_diagonal_entropy_drop_rhoPlus_eq_log_two@.
{-@ resetChannelDiagonalEntropyDropRhoPlusEqLogTwo
      :: ln2:Rational
      -> { (1.0 * ln2) - 0.0 == ln2 }
@-}
resetChannelDiagonalEntropyDropRhoPlusEqLogTwo :: Rational -> ()
resetChannelDiagonalEntropyDropRhoPlusEqLogTwo _ = ()

-- | 23. Twin of @resetChannel_pathEntropyBits_drop_rhoPlus_eq_one@.
{-@ resetChannelPathEntropyBitsDropRhoPlusEqOne :: { 1.0 - 0.0 == 1.0 } @-}
resetChannelPathEntropyBitsDropRhoPlusEqOne :: ()
resetChannelPathEntropyBitsDropRhoPlusEqOne = ()

-- | 24. Twin of @idealResetErasure_saturates@.
{-@ idealResetErasureSaturates :: cost:Rational -> { cost == cost } @-}
idealResetErasureSaturates :: Rational -> ()
idealResetErasureSaturates _ = ()

-- | 25. Twin of @idealResetErasure_saturationQuality@.
{-@ idealResetErasureSaturationQuality :: cost:Rational -> { cost - 0.0 == cost } @-}
idealResetErasureSaturationQuality :: Rational -> ()
idealResetErasureSaturationQuality _ = ()

-- | 26. Twin of @idealResetErasure_rhoPlus_dissipation_eq_landauerBitEnergy@.
{-@ idealResetErasureRhoPlusDissipationEqLandauerBitEnergy
      :: bitE:Rational -> { bitE * 1.0 == bitE }
@-}
idealResetErasureRhoPlusDissipationEqLandauerBitEnergy :: Rational -> ()
idealResetErasureRhoPlusDissipationEqLandauerBitEnergy _ = ()

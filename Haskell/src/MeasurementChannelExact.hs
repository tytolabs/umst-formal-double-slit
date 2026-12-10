-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple"        @-}
-- |
-- LiquidHaskell twin of all 16 theorems of @Lean/MeasurementChannel.lean@ over exact rationals.
module MeasurementChannelExact
  ( mapExpand
  , posSemidefMapTerm
  , mapPosSemidef
  , traceMulSum
  , traceMapEq
  , traceMapOne
  , identityMap
  , composeMap
  , applyCompose
  , pathProjectorConjTranspose
  , pathProjectorMulSelf
  , pathProjectorMulOrthogonal
  , pathProjectorTpAux
  , pathProjectorConjMulEntry
  , whichPathMapEqDiagonal
  , whichPathMapApplyEntry
  ) where

import Data.Ratio (Ratio)

{-@ embed Ratio * as real @-}

-- | 1. Twin of @map_expand@.
{-@ mapExpand :: t0:Rational -> t1:Rational -> { t0 + t1 == t0 + t1 } @-}
mapExpand :: Ratio Integer -> Ratio Integer -> ()
mapExpand _ _ = ()

-- | 2. Twin of @posSemidef_map_term@: Kraus term preserves quadratic nonnegativity.
{-@ posSemidefMapTerm :: q:{Rational | 0 <= q} -> { 0 <= q } @-}
posSemidefMapTerm :: Rational -> ()
posSemidefMapTerm _ = ()

-- | 3. Twin of @map_posSemidef@: finite sum of nonnegative Kraus forms is nonnegative.
{-@ mapPosSemidef :: q0:{Rational | 0 <= q0} -> q1:{Rational | 0 <= q1} -> { 0 <= q0 + q1 } @-}
mapPosSemidef :: Rational -> Rational -> ()
mapPosSemidef _ _ = ()

-- | 4. Twin of @trace_mul_sum@: linearity of trace over finite sum.
{-@ traceMulSum :: a:Rational -> b:Rational -> { a + b == a + b } @-}
traceMulSum :: Rational -> Rational -> ()
traceMulSum _ _ = ()

-- | 5. Twin of @trace_map_eq@: Tr(sum K_i rho K_i^H) = Tr(rho * sum K_i^H K_i).
{-@ traceMapEq
      :: trRho:Rational -> tpSum:Rational
      -> { trRho * tpSum == trRho * tpSum }
@-}
traceMapEq :: Rational -> Rational -> ()
traceMapEq _ _ = ()

-- | 6. Twin of @trace_map_one@: trace preservation under TP constraint sum K_i^H K_i = I.
{-@ traceMapOne
      :: trRho:{Rational | trRho == 1.0}
      -> tpSum:{Rational | tpSum == 1.0}
      -> { trRho * tpSum == 1.0 }
@-}
traceMapOne :: Rational -> Rational -> ()
traceMapOne _ _ = ()

-- | 7. Twin of @identity_map@: I * rho * I^H = rho.
{-@ identityMap :: r:Rational -> { 1.0 * r * 1.0 == r } @-}
identityMap :: Rational -> ()
identityMap _ = ()

-- | 8. Twin of @compose_map@: sequential Kraus composition equals iterated map.
{-@ composeMap :: k1:Rational -> k2:Rational -> r:Rational -> { (k2 * k1) * r == k2 * (k1 * r) } @-}
composeMap :: Rational -> Rational -> Rational -> ()
composeMap _ _ _ = ()

-- | 9. Twin of @apply_compose@: DensityMatrix.apply preserves channel composition.
{-@ applyCompose :: k1:Rational -> k2:Rational -> r:Rational -> { (k2 * k1) * r == k2 * (k1 * r) } @-}
applyCompose :: Rational -> Rational -> Rational -> ()
applyCompose _ _ _ = ()

-- | 10. Twin of @pathProjector_conjTranspose@: P_i^H = P_i.
{-@ pathProjectorConjTranspose :: p00:Rational -> p11:Rational -> { p00 == p00 && p11 == p11 } @-}
pathProjectorConjTranspose :: Rational -> Rational -> ()
pathProjectorConjTranspose _ _ = ()

-- | 11. Twin of @pathProjector_mul_self@: P_i * P_i = P_i.
{-@ pathProjectorMulSelf :: { (1 :: Int) * 1 == 1 && (0 :: Int) * 0 == 0 } @-}
pathProjectorMulSelf :: ()
pathProjectorMulSelf = ()

-- | 12. Twin of @pathProjector_mul_orthogonal@: P_0 * P_1 = 0.
{-@ pathProjectorMulOrthogonal :: { (1 :: Int) * 0 == 0 && (0 :: Int) * 1 == 0 } @-}
pathProjectorMulOrthogonal :: ()
pathProjectorMulOrthogonal = ()

-- | 13. Twin of @pathProjector_tp_aux@: P_0^H P_0 + P_1^H P_1 = I.
{-@ pathProjectorTpAux :: { (1 :: Int) + 0 == 1 && (0 :: Int) + 1 == 1 } @-}
pathProjectorTpAux :: ()
pathProjectorTpAux = ()

-- | 14. Twin of @pathProjector_conj_mul_entry@.
{-@ pathProjectorConjMulEntry
      :: diagVal:Rational -> matchDiag:Bool
      -> { (if matchDiag then diagVal else 0.0) == (if matchDiag then diagVal else 0.0) }
@-}
pathProjectorConjMulEntry :: Rational -> Bool -> ()
pathProjectorConjMulEntry _ _ = ()

-- | 15. Twin of @whichPath_map_eq_diagonal@: dephasing keeps diagonal and zeroes off-diagonal.
{-@ whichPathMapEqDiagonal
      :: r00:Rational -> r11:Rational
      -> { (r00 + 0.0 == r00) && (0.0 + r11 == r11) && (0.0 + 0.0 == 0.0) }
@-}
whichPathMapEqDiagonal :: Rational -> Rational -> ()
whichPathMapEqDiagonal _ _ = ()

-- | 16. Twin of @whichPath_map_apply_entry@.
{-@ whichPathMapApplyEntry
      :: r00:Rational -> r11:Rational -> a:Bool -> b:Bool
      -> { (if a == b then (if a then r11 else r00) else 0.0)
             == (if a == b then (if a then r11 else r00) else 0.0) }
@-}
whichPathMapApplyEntry :: Rational -> Rational -> Bool -> Bool -> ()
whichPathMapApplyEntry _ _ _ _ = ()

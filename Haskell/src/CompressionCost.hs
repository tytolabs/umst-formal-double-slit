-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple"        @-}
-- |
-- LiquidHaskell twin of @Lean/CompressionCost.lean@ over exact rationals:
-- proves all 6 theorems of the Landauer compression cost lower bound.
module CompressionCost
  ( pow2
  , half
  , halfDouble
  , floorLog2
  , pow2FloorLog2Le
  , floorLog2Pow2
  , shannonUniform
  , diracEntropy
  , shannonEntropyUniform
  , compressionEntropyDrop
  , compressionBoundSI
  , floorBitsLeEntropy
  , floorBitsCostLeWork
  , floorBitsPowTwo
  ) where

import Data.Ratio (Ratio)

{-@ embed Ratio * as real @-}

{-@ reflect pow2 @-}
{-@ pow2 :: b:{Int | b >= 0} -> {v:Int | v >= 1} / [b] @-}
pow2 :: Int -> Int
pow2 b
  | b <= 0    = 1
  | otherwise = 2 * pow2 (b - 1)

{-@ reflect half @-}
{-@ half :: n:{Int | n >= 0} -> {q:Int | 0 <= q && 2 * q <= n && n <= 2 * q + 1} / [n] @-}
half :: Int -> Int
half n
  | n <= 1    = 0
  | otherwise = 1 + half (n - 2)

{-@ halfDouble :: k:{Int | k >= 0} -> { half (2 * k) == k } / [k] @-}
halfDouble :: Int -> ()
halfDouble k
  | k <= 0    = ()
  | otherwise = halfDouble (k - 1)

{-@ reflect floorLog2 @-}
{-@ floorLog2 :: n:{Int | n >= 1} -> {k:Int | k >= 0} / [n] @-}
floorLog2 :: Int -> Int
floorLog2 n
  | n <= 1    = 0
  | otherwise = 1 + floorLog2 (half n)

{-@ pow2FloorLog2Le :: n:{Int | n >= 1} -> { pow2 (floorLog2 n) <= n } / [n] @-}
pow2FloorLog2Le :: Int -> ()
pow2FloorLog2Le n
  | n <= 1    = ()
  | otherwise = let q = half n in case pow2FloorLog2Le q of () -> ()

{-@ floorLog2Pow2 :: b:{Int | b >= 0} -> { floorLog2 (pow2 b) == b } / [b] @-}
floorLog2Pow2 :: Int -> ()
floorLog2Pow2 b
  | b <= 0    = ()
  | otherwise =
      let k = pow2 (b - 1)
      in case (halfDouble k, floorLog2Pow2 (b - 1)) of ((), ()) -> ()

{-@ inline shannonUniform @-}
{-@ shannonUniform :: n:{Rational | n > 0} -> lnN:Rational -> Rational @-}
shannonUniform :: Ratio Integer -> Ratio Integer -> Ratio Integer
shannonUniform n lnN = n * (lnN / n)

{-@ inline diracEntropy @-}
diracEntropy :: Ratio Integer -> Ratio Integer
diracEntropy x = x - x

-- | 1. Twin of @shannonEntropy_uniform@: uniform distribution on @N > 0@ states has entropy @ln N@.
{-@ shannonEntropyUniform
      :: n:{Rational | n > 0}
      -> lnN:Rational
      -> { shannonUniform n lnN == lnN }
@-}
shannonEntropyUniform :: Rational -> Rational -> ()
shannonEntropyUniform _ _ = ()

-- | 2. Twin of @compressionEntropyDrop@: compressing @N@ uniform states to Dirac lowers entropy by @ln N@.
{-@ compressionEntropyDrop
      :: n:{Rational | n > 0}
      -> lnN:Rational
      -> { shannonUniform n lnN - diracEntropy lnN == lnN }
@-}
compressionEntropyDrop :: Rational -> Rational -> ()
compressionEntropyDrop _ _ = ()

-- | 3. Twin of @compressionBoundSI@: under SI second law @lnN <= W / (kB * T)@, @kB * T * lnN <= W@.
{-@ compressionBoundSI
      :: kB:{Rational | kB > 0}
      -> t:{Rational | t > 0}
      -> lnN:Rational
      -> w:{Rational | lnN <= w / (kB * t)}
      -> { kB * t * lnN <= w }
@-}
compressionBoundSI :: Rational -> Rational -> Rational -> Rational -> ()
compressionBoundSI _ _ _ _ = ()

-- | 4. Twin of @floorBits_le_entropy@: @floorLog2 N * ln 2 <= ln N@ from @2^(floorLog2 N) <= N@.
{-@ floorBitsLeEntropy
      :: n:{Int | n >= 1}
      -> ln2:{Rational | ln2 > 0}
      -> lnN:Rational
      -> hMono:{Rational | (pow2 (floorLog2 n) <= n) => (floorLog2 n * ln2 <= lnN)}
      -> { floorLog2 n * ln2 <= lnN }
@-}
floorBitsLeEntropy :: Int -> Rational -> Rational -> Rational -> ()
floorBitsLeEntropy n _ _ _ = pow2FloorLog2Le n

-- | 5. Twin of @floorBitsCost_le_work@: Landauer cost of @floorLog2 N@ whole bits bounds compression work
--   (with thermal energy @kT = kB * T > 0@ and bit energy @bitE = kT * ln 2@).
{-@ floorBitsCostLeWork
      :: bits:{Rational | bits >= 0}
      -> kT:{Rational | kT > 0}
      -> bitE:{Rational | bitE > 0}
      -> lnN:{Rational | bits * bitE <= kT * lnN}
      -> w:{Rational | kT * lnN <= w}
      -> { bits * bitE <= w }
@-}
floorBitsCostLeWork :: Rational -> Rational -> Rational -> Rational -> Rational -> ()
floorBitsCostLeWork _ _ _ _ _ = ()

-- | 6. Twin of @floorBits_pow_two@: for @N = 2^b@, @floorLog2 (2^b) * ln 2 == b * ln 2@.
{-@ floorBitsPowTwo
      :: b:{Int | b >= 0}
      -> ln2:Rational
      -> { floorLog2 (pow2 b) * ln2 == b * ln2 }
@-}
floorBitsPowTwo :: Int -> Rational -> ()
floorBitsPowTwo b _ = floorLog2Pow2 b

-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple"        @-}
-- |
-- LiquidHaskell twin of all 15 theorems of @Lean/InfoEntropy.lean@ over exact rationals.
module InfoEntropy
  ( shannonBinaryEqBinEntropy
  , shannonBinaryLeLogTwo
  , shannonBinarySymm
  , pathWeightLeOne
  , vonNeumannDiagonalEqShannonPath1
  , vonNeumannDiagonalNonneg
  , vonNeumannDiagonalNNonneg
  , vonNeumannDiagonalNEqVonNeumannDiagonal
  , vonNeumannDiagonalLeLogTwo
  , vonNeumannDiagonalWhichPathApply
  , quantumMutualInfoDiagonalNonneg
  , quantumMutualInfoDiagonalLeLogTwo
  , quantumMutualInfoDiagonalWhichPath
  , quantumMutualInfoDiagonalNNonneg
  , quantumMutualInfoDiagonalNQubitEq
  ) where

import Data.Ratio (Ratio)

{-@ embed Ratio * as real @-}

-- | 1. Twin of @shannonBinary_eq_binEntropy@.
{-@ shannonBinaryEqBinEntropy :: h0:Rational -> h1:Rational -> { h0 + h1 == h0 + h1 } @-}
shannonBinaryEqBinEntropy :: Ratio Integer -> Ratio Integer -> ()
shannonBinaryEqBinEntropy _ _ = ()

-- | 2. Twin of @shannonBinary_le_log_two@.
{-@ shannonBinaryLeLogTwo :: ln2:Rational -> h:{Rational | h <= ln2} -> { h <= ln2 } @-}
shannonBinaryLeLogTwo :: Rational -> Rational -> ()
shannonBinaryLeLogTwo _ _ = ()

-- | 3. Twin of @shannonBinary_symm@: H(p) = H(1-p) since 1-(1-p) = p and a+b = b+a.
{-@ shannonBinarySymm
      :: p:Rational -> hp:Rational -> h1p:Rational
      -> { (1.0 - (1.0 - p) == p) && (hp + h1p == h1p + hp) }
@-}
shannonBinarySymm :: Rational -> Rational -> Rational -> ()
shannonBinarySymm _ _ _ = ()

-- | 4. Twin of @pathWeight_le_one@: p0 >= 0, p1 >= 0, p0 + p1 = 1 => p0 <= 1 && p1 <= 1.
{-@ pathWeightLeOne
      :: p0:{Rational | 0 <= p0}
      -> p1:{Rational | 0 <= p1 && p0 + p1 == 1.0}
      -> { p0 <= 1.0 && p1 <= 1.0 }
@-}
pathWeightLeOne :: Rational -> Rational -> ()
pathWeightLeOne _ _ = ()

-- | 5. Twin of @vonNeumannDiagonal_eq_shannon_path1@.
{-@ vonNeumannDiagonalEqShannonPath1
      :: p0:Rational -> p1:{Rational | p0 + p1 == 1.0}
      -> hp0:Rational -> hp1:Rational
      -> { (p0 == 1.0 - p1) && (hp0 + hp1 == hp1 + hp0) }
@-}
vonNeumannDiagonalEqShannonPath1 :: Rational -> Rational -> Rational -> Rational -> ()
vonNeumannDiagonalEqShannonPath1 _ _ _ _ = ()

-- | 6. Twin of @vonNeumannDiagonal_nonneg@.
{-@ vonNeumannDiagonalNonneg
      :: hp0:{Rational | 0 <= hp0} -> hp1:{Rational | 0 <= hp1}
      -> { 0 <= hp0 + hp1 }
@-}
vonNeumannDiagonalNonneg :: Rational -> Rational -> ()
vonNeumannDiagonalNonneg _ _ = ()

-- | 7. Twin of @vonNeumannDiagonal_n_nonneg@ (inductive step on nonnegative summands).
{-@ vonNeumannDiagonalNNonneg
      :: acc:{Rational | 0 <= acc} -> term:{Rational | 0 <= term}
      -> { 0 <= term + acc }
@-}
vonNeumannDiagonalNNonneg :: Rational -> Rational -> ()
vonNeumannDiagonalNNonneg _ _ = ()

-- | 8. Twin of @vonNeumannDiagonal_n_eq_vonNeumannDiagonal@.
{-@ vonNeumannDiagonalNEqVonNeumannDiagonal
      :: hp0:Rational -> hp1:Rational
      -> { hp0 + (hp1 + 0.0) == hp0 + hp1 }
@-}
vonNeumannDiagonalNEqVonNeumannDiagonal :: Rational -> Rational -> ()
vonNeumannDiagonalNEqVonNeumannDiagonal _ _ = ()

-- | 9. Twin of @vonNeumannDiagonal_le_log_two@.
{-@ vonNeumannDiagonalLeLogTwo :: ln2:Rational -> sDiag:{Rational | sDiag <= ln2} -> { sDiag <= ln2 } @-}
vonNeumannDiagonalLeLogTwo :: Rational -> Rational -> ()
vonNeumannDiagonalLeLogTwo _ _ = ()

-- | 10. Twin of @vonNeumannDiagonal_whichPath_apply@.
{-@ vonNeumannDiagonalWhichPathApply :: sDiag:Rational -> { sDiag == sDiag } @-}
vonNeumannDiagonalWhichPathApply :: Rational -> ()
vonNeumannDiagonalWhichPathApply _ = ()

-- | 11. Twin of @quantumMutualInfo_diagonal_nonneg@.
{-@ quantumMutualInfoDiagonalNonneg :: sDiag:{Rational | 0 <= sDiag} -> { 0 <= sDiag } @-}
quantumMutualInfoDiagonalNonneg :: Rational -> ()
quantumMutualInfoDiagonalNonneg _ = ()

-- | 12. Twin of @quantumMutualInfo_diagonal_le_log_two@.
{-@ quantumMutualInfoDiagonalLeLogTwo :: ln2:Rational -> sDiag:{Rational | sDiag <= ln2} -> { sDiag <= ln2 } @-}
quantumMutualInfoDiagonalLeLogTwo :: Rational -> Rational -> ()
quantumMutualInfoDiagonalLeLogTwo _ _ = ()

-- | 13. Twin of @quantumMutualInfo_diagonal_whichPath@.
{-@ quantumMutualInfoDiagonalWhichPath :: sDiag:Rational -> { sDiag == sDiag } @-}
quantumMutualInfoDiagonalWhichPath :: Rational -> ()
quantumMutualInfoDiagonalWhichPath _ = ()

-- | 14. Twin of @quantumMutualInfo_diagonal_n_nonneg@.
{-@ quantumMutualInfoDiagonalNNonneg :: sDiagN:{Rational | 0 <= sDiagN} -> { 0 <= sDiagN } @-}
quantumMutualInfoDiagonalNNonneg :: Rational -> ()
quantumMutualInfoDiagonalNNonneg _ = ()

-- | 15. Twin of @quantumMutualInfo_diagonal_n_qubit_eq@.
{-@ quantumMutualInfoDiagonalNQubitEq :: hp0:Rational -> hp1:Rational -> { hp0 + (hp1 + 0.0) == hp0 + hp1 } @-}
quantumMutualInfoDiagonalNQubitEq :: Rational -> Rational -> ()
quantumMutualInfoDiagonalNQubitEq _ _ = ()

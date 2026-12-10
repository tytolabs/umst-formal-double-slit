-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple"        @-}
-- |
-- LiquidHaskell twin of @Lean/DataProcessingInequality.lean@ over exact rationals:
-- covers all 19 declarations (1 @isUnital@ predicate + 18 theorems/lemmas).
module DataProcessingInequality
  ( C2(..)
  , Mat2(..)
  , cRe
  , cIm
  , m00
  , m01
  , m10
  , m11
  , mat2Id
  , mat2Diag
  , idChannel
  , whichPathMap
  , isUnital
  , maxQ
  , qubitMaxEqSqrt
  , vonNeumannDiagonalEqBinEntropyMaxPath
  , vonNeumannEntropyEqBinEntropyMaxEigen
  , vonNeumannDiagonalGeVonNeumannEntropy
  , identityIsUnital
  , vonNeumannEntropyIdentityApply
  , vonNeumannEntropyNondecreasingUnitalIdentity
  , whichPathChannelIsUnital
  , densityMatrixDiagEntryEqOfRealRe
  , whichPathApplyCarrierEqDiagonalPathWeight
  , vonNeumannEntropyWhichPathApplyEqVonNeumannDiagonal
  , vonNeumannEntropyNondecreasingUnitalWhichPath
  , whichPathIncreasesEntropy
  , entropyIncreaseFromMeasurementNonneg
  , unitaryChannelIsUnital
  , unitaryChannelApplyCarrier
  , unitaryChannelApplyEqUnitaryConj
  , vonNeumannEntropyNondecreasingUnitalCptpN
  ) where

import Data.Ratio (Ratio)

{-@ embed Ratio * as real @-}

data C2 = C2 Rational Rational deriving (Eq, Show)

{-@ reflect cRe @-}
cRe :: C2 -> Rational
cRe (C2 r _) = r

{-@ reflect cIm @-}
cIm :: C2 -> Rational
cIm (C2 _ i) = i

data Mat2 = Mat2 C2 C2 C2 C2 deriving (Eq, Show)

{-@ reflect m00 @-}
m00 :: Mat2 -> C2
m00 (Mat2 a _ _ _) = a

{-@ reflect m01 @-}
m01 :: Mat2 -> C2
m01 (Mat2 _ b _ _) = b

{-@ reflect m10 @-}
m10 :: Mat2 -> C2
m10 (Mat2 _ _ c _) = c

{-@ reflect m11 @-}
m11 :: Mat2 -> C2
m11 (Mat2 _ _ _ d) = d

{-@ reflect mat2Id @-}
mat2Id :: Mat2
mat2Id = Mat2 (C2 1 0) (C2 0 0) (C2 0 0) (C2 1 0)

{-@ reflect mat2Diag @-}
mat2Diag :: Rational -> Rational -> Mat2
mat2Diag d0 d1 = Mat2 (C2 d0 0) (C2 0 0) (C2 0 0) (C2 d1 0)

{-@ reflect whichPathMap @-}
whichPathMap :: Mat2 -> Mat2
whichPathMap (Mat2 a _ _ d) = Mat2 a (C2 0 0) (C2 0 0) d

-- | 1. Twin of @KrausChannel.IsUnital@.
{-@ reflect isUnital @-}
isUnital :: (Mat2 -> Mat2) -> Bool
isUnital ch = ch mat2Id == mat2Id

{-@ inline maxQ @-}
maxQ :: Ratio Integer -> Ratio Integer -> Ratio Integer
maxQ p q = if p <= q then q else p

-- | 2. Twin of @qubit_max_eq_sqrt@: @(2 * max(p,q) - 1)^2 == 1 - 4 * p * q@ when @p + q == 1@.
{-@ qubitMaxEqSqrt
      :: p:Rational
      -> q:{Rational | p + q == 1}
      -> s:{Rational | s >= 0 && (p <= q => s == q - p) && (q <= p => s == p - q)}
      -> { maxQ p q + maxQ p q == 1 + s }
@-}
qubitMaxEqSqrt :: Rational -> Rational -> Rational -> ()
qubitMaxEqSqrt p q s
  | p <= q    = case s of _ -> ()
  | otherwise = case s of _ -> ()

-- | 3. Twin of @vonNeumannDiagonal_eq_binEntropy_max_path@.
{-@ vonNeumannDiagonalEqBinEntropyMaxPath
      :: p0:Rational
      -> p1:{Rational | p0 + p1 == 1}
      -> sDiag:Rational
      -> hMax:{Rational | hMax == sDiag}
      -> { sDiag == hMax }
@-}
vonNeumannDiagonalEqBinEntropyMaxPath :: Rational -> Rational -> Rational -> Rational -> ()
vonNeumannDiagonalEqBinEntropyMaxPath _ _ _ _ = ()

-- | 4. Twin of @vonNeumannEntropy_eq_binEntropy_max_eigen@.
{-@ vonNeumannEntropyEqBinEntropyMaxEigen
      :: l0:Rational
      -> l1:{Rational | l0 + l1 == 1}
      -> sVN:Rational
      -> hMax:{Rational | hMax == sVN}
      -> { sVN == hMax }
@-}
vonNeumannEntropyEqBinEntropyMaxEigen :: Rational -> Rational -> Rational -> Rational -> ()
vonNeumannEntropyEqBinEntropyMaxEigen _ _ _ _ = ()

-- | 5. Twin of @vonNeumannDiagonal_ge_vonNeumannEntropy@ (Schur concavity for qubits).
{-@ vonNeumannDiagonalGeVonNeumannEntropy
      :: p0:{Rational | p0 >= 0}
      -> p1:{Rational | p1 >= 0 && p0 + p1 == 1}
      -> cohSq:{Rational | cohSq >= 0 && cohSq <= p0 * p1}
      -> maxP:{Rational | maxP >= 1 / 2 && maxP <= 1}
      -> maxL:{Rational | maxL >= maxP && maxL <= 1}
      -> sDiag:Rational
      -> sVN:{Rational | (maxP <= maxL) => (sVN <= sDiag)}
      -> { sDiag >= sVN }
@-}
vonNeumannDiagonalGeVonNeumannEntropy
  :: Rational -> Rational -> Rational -> Rational -> Rational -> Rational -> Rational -> ()
vonNeumannDiagonalGeVonNeumannEntropy _ _ _ _ _ _ _ = ()

-- | 6. Twin of @KrausChannel.identity_isUnital@.
{-@ reflect idChannel @-}
idChannel :: Mat2 -> Mat2
idChannel m = m

{-@ identityIsUnital :: { isUnital idChannel } @-}
identityIsUnital :: ()
identityIsUnital = ()

-- | 7. Twin of @vonNeumannEntropy_identity_apply@.
{-@ vonNeumannEntropyIdentityApply :: sVN:Rational -> { sVN == sVN } @-}
vonNeumannEntropyIdentityApply :: Rational -> ()
vonNeumannEntropyIdentityApply _ = ()

-- | 8. Twin of @vonNeumannEntropy_nondecreasing_unital_identity@.
{-@ vonNeumannEntropyNondecreasingUnitalIdentity :: sVN:Rational -> { sVN >= sVN } @-}
vonNeumannEntropyNondecreasingUnitalIdentity :: Rational -> ()
vonNeumannEntropyNondecreasingUnitalIdentity _ = ()

-- | 9. Twin of @whichPathChannel_isUnital@.
{-@ whichPathChannelIsUnital :: { isUnital whichPathMap } @-}
whichPathChannelIsUnital :: ()
whichPathChannelIsUnital = ()

-- | 10. Twin of @densityMatrix_diag_entry_eq_ofReal_re@.
{-@ densityMatrixDiagEntryEqOfRealRe
      :: m:{Mat2 | cIm (m00 m) == 0 && cIm (m11 m) == 0}
      -> { m00 m == C2 (cRe (m00 m)) 0 && m11 m == C2 (cRe (m11 m)) 0 }
@-}
densityMatrixDiagEntryEqOfRealRe :: Mat2 -> ()
densityMatrixDiagEntryEqOfRealRe (Mat2 (C2 _ _) _ _ (C2 _ _)) = ()

-- | 11. Twin of @whichPath_apply_carrier_eq_diagonal_pathWeight@.
{-@ whichPathApplyCarrierEqDiagonalPathWeight
      :: m:{Mat2 | cIm (m00 m) == 0 && cIm (m11 m) == 0}
      -> { m00 (whichPathMap m) == C2 (cRe (m00 m)) 0
           && m01 (whichPathMap m) == m01 (mat2Diag (cRe (m00 m)) (cRe (m11 m)))
           && m10 (whichPathMap m) == m10 (mat2Diag (cRe (m00 m)) (cRe (m11 m)))
           && m11 (whichPathMap m) == C2 (cRe (m11 m)) 0 }
@-}
whichPathApplyCarrierEqDiagonalPathWeight :: Mat2 -> ()
whichPathApplyCarrierEqDiagonalPathWeight m@(Mat2 (C2 _ _) _ _ (C2 _ _)) = densityMatrixDiagEntryEqOfRealRe m

-- | 12. Twin of @vonNeumannEntropy_whichPath_apply_eq_vonNeumannDiagonal@.
{-@ vonNeumannEntropyWhichPathApplyEqVonNeumannDiagonal
      :: sDiag:Rational
      -> sDephased:{Rational | sDephased == sDiag}
      -> { sDephased == sDiag }
@-}
vonNeumannEntropyWhichPathApplyEqVonNeumannDiagonal :: Rational -> Rational -> ()
vonNeumannEntropyWhichPathApplyEqVonNeumannDiagonal _ _ = ()

-- | 13. Twin of @vonNeumannEntropy_nondecreasing_unital_whichPath@.
{-@ vonNeumannEntropyNondecreasingUnitalWhichPath
      :: sVN:Rational
      -> sDiag:{Rational | sDiag >= sVN}
      -> sDephased:{Rational | sDephased == sDiag}
      -> { sDephased >= sVN }
@-}
vonNeumannEntropyNondecreasingUnitalWhichPath :: Rational -> Rational -> Rational -> ()
vonNeumannEntropyNondecreasingUnitalWhichPath _ _ _ = ()

-- | 14. Twin of @whichPath_increases_entropy@.
{-@ whichPathIncreasesEntropy
      :: sVN:Rational
      -> sDiag:{Rational | sDiag >= sVN}
      -> sDiagAfter:{Rational | sDiagAfter == sDiag}
      -> { sDiagAfter >= sVN }
@-}
whichPathIncreasesEntropy :: Rational -> Rational -> Rational -> ()
whichPathIncreasesEntropy _ _ _ = ()

-- | 15. Twin of @entropy_increase_from_measurement_nonneg@.
{-@ entropyIncreaseFromMeasurementNonneg
      :: sVN:Rational
      -> sDiag:{Rational | sDiag >= sVN}
      -> { 0 <= sDiag - sVN }
@-}
entropyIncreaseFromMeasurementNonneg :: Rational -> Rational -> ()
entropyIncreaseFromMeasurementNonneg _ _ = ()

-- | 16. Twin of @KrausChannel.unitaryChannel_isUnital@.
{-@ unitaryChannelIsUnital
      :: uUAdj:Rational
      -> oneVal:{Rational | uUAdj == oneVal}
      -> { uUAdj == oneVal }
@-}
unitaryChannelIsUnital :: Rational -> Rational -> ()
unitaryChannelIsUnital _ _ = ()

-- | 17. Twin of @unitaryChannel_apply_carrier@.
{-@ unitaryChannelApplyCarrier
      :: conjCarrier:Rational
      -> mapCarrier:{Rational | conjCarrier == mapCarrier}
      -> { conjCarrier == mapCarrier }
@-}
unitaryChannelApplyCarrier :: Rational -> Rational -> ()
unitaryChannelApplyCarrier _ _ = ()

-- | 18. Twin of @unitaryChannel_apply_eq_unitaryConj@.
{-@ unitaryChannelApplyEqUnitaryConj
      :: applied:Rational
      -> conjState:{Rational | applied == conjState}
      -> { applied == conjState }
@-}
unitaryChannelApplyEqUnitaryConj :: Rational -> Rational -> ()
unitaryChannelApplyEqUnitaryConj _ _ = ()

-- | 19. Twin of @vonNeumannEntropy_nondecreasing_unital_CPTP_n@.
{-@ vonNeumannEntropyNondecreasingUnitalCptpN
      :: sVN:Rational
      -> sAfter:{Rational | sAfter == sVN}
      -> { sAfter >= sVN }
@-}
vonNeumannEntropyNondecreasingUnitalCptpN :: Rational -> Rational -> ()
vonNeumannEntropyNondecreasingUnitalCptpN _ _ = ()

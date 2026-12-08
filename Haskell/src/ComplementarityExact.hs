-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple"        @-}
-- |
-- Twin of Lean complementarity (@knowing.englert@) and which-path coherence
-- collapse (@knowing.channel.whichPath_collapse@) over the exact rationals.
-- Checked SAFE by LiquidHaskell when @lib:liquid-twins@ builds; QuickCheck
-- in @test/Main.hs@ remains the runtime check beside the proof.
module ComplementarityExact
  ( PathDensity (..)
  , p0Of
  , p1Of
  , cohOf
  , distinguishability
  , fringeVisibility
  , whichPathCollapse
  , englert_complementarity
  , whichPath_collapse_zeroes_coherence
  ) where

import Data.Ratio (Ratio)

{-@ embed Ratio * as real @-}

data PathDensity = PathDensity
  { pdP0  :: Ratio Integer
  , pdP1  :: Ratio Integer
  , pdCoh :: Ratio Integer
  } deriving (Eq, Show)

{-@ reflect p0Of @-}
p0Of :: PathDensity -> Rational
p0Of (PathDensity p0 _ _) = p0

{-@ reflect p1Of @-}
p1Of :: PathDensity -> Rational
p1Of (PathDensity _ p1 _) = p1

{-@ reflect cohOf @-}
cohOf :: PathDensity -> Rational
cohOf (PathDensity _ _ c) = c

{-@ reflect distinguishability @-}
distinguishability :: Rational -> Rational -> Rational
distinguishability p0 p1 = p0 - p1

{-@ reflect fringeVisibility @-}
fringeVisibility :: Rational -> Rational
fringeVisibility c = 2 * c

{-@ reflect whichPathCollapse @-}
whichPathCollapse :: PathDensity -> PathDensity
whichPathCollapse (PathDensity p0 p1 c) = PathDensity p0 p1 (c - c)

-- | Twin of @knowing.englert@: for any valid path density matrix with @p0 + p1 = 1@
-- and @|c|^2 <= p0 * p1@, Englert duality @D^2 + V^2 <= 1@ holds identically.
{-@ englert_complementarity
      :: p0:{Rational | 0 <= p0 && p0 <= 1}
      -> p1:{Rational | p1 = 1 - p0}
      -> c:{Rational | 0 <= c && c * c <= p0 * p1}
      -> { distinguishability p0 p1 * distinguishability p0 p1
           + fringeVisibility c * fringeVisibility c <= 1 }
@-}
englert_complementarity :: Rational -> Rational -> Rational -> ()
englert_complementarity _ _ _ = ()

-- | Twin of @knowing.channel.whichPath_collapse@: Lüders which-path measurement
-- zeroes off-diagonal coherence while preserving diagonal populations and trace.
{-@ whichPath_collapse_zeroes_coherence
      :: rho:PathDensity
      -> { cohOf (whichPathCollapse rho) = 0
           && p0Of (whichPathCollapse rho) = p0Of rho
           && p1Of (whichPathCollapse rho) = p1Of rho
           && p0Of (whichPathCollapse rho) + p1Of (whichPathCollapse rho) = p0Of rho + p1Of rho }
@-}
whichPath_collapse_zeroes_coherence :: PathDensity -> ()
whichPath_collapse_zeroes_coherence (PathDensity _ _ _) = ()

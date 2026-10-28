-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
-- |
-- Twin of Lean/EpistemicGalois.lean, Coq/EpistemicGalois.v and Agda/EpistemicGalois.agda over the exact rationals:
-- for a positive bit energy b the energy an information requirement needs (requiredEnergy, I times b) and the
-- information an energy budget buys (acquirableInfo, E over b) form a Galois connection, each map is monotone, and
-- the two are inverse. Lean takes b to be the Landauer bit energy k_B T ln 2 at a positive temperature; as in the Agda
-- twin the bit energy is an argument whose positivity the refinement type requires, and a path probe's budget bound
-- is stated in nats at the bit energy kT (the measurement cost kT times the information in nats, the cost in bits at
-- k_B T ln 2). Each theorem is a LiquidHaskell proof, checked when the cabal library liquid-twins builds; the
-- rationals are the reals of the solver. The Double module EpistemicGalois keeps its executable properties.
module EpistemicGaloisExact
  ( requiredEnergy
  , acquirableInfo
  , measurementCostNats
  , requiredEnergy_mono
  , acquirableInfo_mono
  , landauer_galois_connection
  , requiredEnergy_acquirableInfo
  , acquirableInfo_requiredEnergy
  , probe_budget_iff_info_bound
  ) where

import Data.Ratio (Ratio)

{-@ embed Ratio * as real @-}

-- | The energy @i@ units of information need at bit energy @b@ (the left adjoint).
{-@ reflect requiredEnergy @-}
requiredEnergy :: Ratio Integer -> Ratio Integer -> Ratio Integer
requiredEnergy b i = i * b

-- | The information an energy budget @e@ buys at a positive bit energy @b@ (the right adjoint).
{-@ reflect acquirableInfo @-}
{-@ acquirableInfo :: b:{Rational | b > 0} -> e:Rational -> Rational @-}
acquirableInfo :: Rational -> Rational -> Rational
acquirableInfo b e = e / b

-- | The measurement cost of information @mi@ in nats at the bit energy @kT@.
{-@ reflect measurementCostNats @-}
measurementCostNats :: Rational -> Rational -> Rational
measurementCostNats kT mi = kT * mi

{-@ requiredEnergy_mono
      :: b:{Rational | b >= 0} -> i1:Rational -> i2:Rational -> {_:() | i1 <= i2}
      -> { requiredEnergy b i1 <= requiredEnergy b i2 } @-}
requiredEnergy_mono :: Rational -> Rational -> Rational -> () -> ()
requiredEnergy_mono _ _ _ _ = ()

{-@ acquirableInfo_mono
      :: b:{Rational | b > 0} -> e1:Rational -> e2:Rational -> {_:() | e1 <= e2}
      -> { acquirableInfo b e1 <= acquirableInfo b e2 } @-}
acquirableInfo_mono :: Rational -> Rational -> Rational -> () -> ()
acquirableInfo_mono _ _ _ _ = ()

{-@ landauer_galois_connection
      :: b:{Rational | b > 0} -> i:Rational -> e:Rational
      -> { requiredEnergy b i <= e <=> i <= acquirableInfo b e } @-}
landauer_galois_connection :: Rational -> Rational -> Rational -> ()
landauer_galois_connection _ _ _ = ()

{-@ requiredEnergy_acquirableInfo
      :: b:{Rational | b > 0} -> e:Rational -> { requiredEnergy b (acquirableInfo b e) == e } @-}
requiredEnergy_acquirableInfo :: Rational -> Rational -> ()
requiredEnergy_acquirableInfo _ _ = ()

{-@ acquirableInfo_requiredEnergy
      :: b:{Rational | b > 0} -> i:Rational -> { acquirableInfo b (requiredEnergy b i) == i } @-}
acquirableInfo_requiredEnergy :: Rational -> Rational -> ()
acquirableInfo_requiredEnergy _ _ = ()

{-@ probe_budget_iff_info_bound
      :: kT:{Rational | kT > 0} -> mi:Rational -> e:Rational
      -> { measurementCostNats kT mi <= e <=> mi <= acquirableInfo kT e } @-}
probe_budget_iff_info_bound :: Rational -> Rational -> Rational -> ()
probe_budget_iff_info_bound kT mi e = landauer_galois_connection kT mi e

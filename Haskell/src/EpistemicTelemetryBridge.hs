-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple"        @-}
-- |
-- LiquidHaskell twin of @Lean/EpistemicTelemetryBridge.lean@ over exact rationals
-- (3 predicates + 11 theorems = 14 declarations).
module EpistemicTelemetryBridge
  ( RuntimeTelemetryAggregate(..)
  , RuntimeTelemetryStep(..)
  , rtaTrajMI
  , rtaEffortCost
  , rtsTrajMI
  , rtsEffortCost
  , runtimeTelemetryAggregateConsistent
  , runtimeTelemetrySchemaConsistentAt
  , runtimeTelemetrySchemaWellFormedAt
  , traceRecordPolicyUtility
  , telemetrySchemaConsistentToPerStepConsistent
  , telemetrySchemaConsistentToAggregateConsistent
  , telemetrySchemaConsistentToNumericTraceConsistent
  , telemetrySchemaConsistentToEmittedRolloutConsistent
  , telemetryAggregateConsistentToNumericTraceConsistent
  , telemetrySchemaConsistentPolicyUtilityEq
  , telemetryAggregateConsistentPolicyUtilityEq
  , ofRolloutSchemaConsistent
  , ofRolloutAggregateConsistent
  , telemetrySchemaConsistentWellFormed
  , ofRolloutSchemaWellFormed
  ) where

import Data.Ratio (Ratio)

{-@ embed Ratio * as real @-}

data RuntimeTelemetryAggregate = RuntimeTelemetryAggregate Rational Rational deriving (Eq, Show)

{-@ reflect rtaTrajMI @-}
rtaTrajMI :: RuntimeTelemetryAggregate -> Rational
rtaTrajMI (RuntimeTelemetryAggregate m _) = m

{-@ reflect rtaEffortCost @-}
rtaEffortCost :: RuntimeTelemetryAggregate -> Rational
rtaEffortCost (RuntimeTelemetryAggregate _ c) = c

data RuntimeTelemetryStep = RuntimeTelemetryStep Rational Rational deriving (Eq, Show)

{-@ reflect rtsTrajMI @-}
rtsTrajMI :: RuntimeTelemetryStep -> Rational
rtsTrajMI (RuntimeTelemetryStep m _) = m

{-@ reflect rtsEffortCost @-}
rtsEffortCost :: RuntimeTelemetryStep -> Rational
rtsEffortCost (RuntimeTelemetryStep _ c) = c

-- | Predicate 1: Twin of @RuntimeTelemetryAggregateConsistent@.
{-@ inline runtimeTelemetryAggregateConsistent @-}
runtimeTelemetryAggregateConsistent :: RuntimeTelemetryAggregate -> Ratio Integer -> Ratio Integer -> Bool
runtimeTelemetryAggregateConsistent tau cumMI cumCost =
  rtaTrajMI tau == cumMI && rtaEffortCost tau == cumCost

-- | Predicate 2: Twin of @RuntimeTelemetrySchemaConsistent@.
{-@ inline runtimeTelemetrySchemaConsistentAt @-}
runtimeTelemetrySchemaConsistentAt :: RuntimeTelemetryStep -> Ratio Integer -> Ratio Integer -> Bool
runtimeTelemetrySchemaConsistentAt st rMI rCost =
  rtsTrajMI st == rMI && rtsEffortCost st == rCost

-- | Predicate 3: Twin of @RuntimeTelemetrySchemaWellFormed@.
{-@ inline runtimeTelemetrySchemaWellFormedAt @-}
runtimeTelemetrySchemaWellFormedAt :: RuntimeTelemetryStep -> Ratio Integer -> Ratio Integer -> Bool
runtimeTelemetrySchemaWellFormedAt st ln2 bitE =
  (ln2 - ln2) <= rtsTrajMI st
  && rtsTrajMI st <= ln2
  && (bitE - bitE) <= rtsEffortCost st
  && rtsEffortCost st <= bitE

{-@ inline traceRecordPolicyUtility @-}
{-@ traceRecordPolicyUtility :: mi:Rational -> cost:Rational -> bitE:{Rational | bitE > 0} -> lam:Rational -> Rational @-}
traceRecordPolicyUtility :: Ratio Integer -> Ratio Integer -> Ratio Integer -> Ratio Integer -> Ratio Integer
traceRecordPolicyUtility mi cost bitE lam = mi - lam * (cost / bitE)

-- | 1. Twin of @telemetrySchemaConsistent_toPerStepConsistent@.
{-@ telemetrySchemaConsistentToPerStepConsistent
      :: rMI:Rational -> rCost:Rational
      -> st:{RuntimeTelemetryStep | runtimeTelemetrySchemaConsistentAt st rMI rCost}
      -> { rtsTrajMI st == rMI && rtsEffortCost st == rCost }
@-}
telemetrySchemaConsistentToPerStepConsistent :: Rational -> Rational -> RuntimeTelemetryStep -> ()
telemetrySchemaConsistentToPerStepConsistent _ _ _ = ()

-- | 2. Twin of @telemetrySchemaConsistent_toAggregateConsistent@.
{-@ telemetrySchemaConsistentToAggregateConsistent
      :: sumMI:Rational -> sumCost:Rational
      -> cumMI:{Rational | sumMI == cumMI}
      -> cumCost:{Rational | sumCost == cumCost}
      -> { sumMI == cumMI && sumCost == cumCost }
@-}
telemetrySchemaConsistentToAggregateConsistent :: Rational -> Rational -> Rational -> Rational -> ()
telemetrySchemaConsistentToAggregateConsistent _ _ _ _ = ()

-- | 3. Twin of @telemetrySchemaConsistent_toNumericTraceConsistent@.
{-@ telemetrySchemaConsistentToNumericTraceConsistent
      :: aggMI:Rational -> aggCost:Rational
      -> cumMI:{Rational | aggMI == cumMI}
      -> cumCost:{Rational | aggCost == cumCost}
      -> { aggMI == cumMI && aggCost == cumCost }
@-}
telemetrySchemaConsistentToNumericTraceConsistent :: Rational -> Rational -> Rational -> Rational -> ()
telemetrySchemaConsistentToNumericTraceConsistent _ _ _ _ = ()

-- | 4. Twin of @telemetrySchemaConsistent_toEmittedRolloutConsistent@.
{-@ telemetrySchemaConsistentToEmittedRolloutConsistent
      :: rMI:Rational -> rCost:Rational
      -> st:{RuntimeTelemetryStep | runtimeTelemetrySchemaConsistentAt st rMI rCost}
      -> { rtsTrajMI st == rMI && rtsEffortCost st == rCost }
@-}
telemetrySchemaConsistentToEmittedRolloutConsistent :: Rational -> Rational -> RuntimeTelemetryStep -> ()
telemetrySchemaConsistentToEmittedRolloutConsistent _ _ _ = ()

-- | 5. Twin of @telemetryAggregateConsistent_toNumericTraceConsistent@.
{-@ telemetryAggregateConsistentToNumericTraceConsistent
      :: cumMI:Rational -> cumCost:Rational
      -> tau:{RuntimeTelemetryAggregate | runtimeTelemetryAggregateConsistent tau cumMI cumCost}
      -> { rtaTrajMI tau == cumMI && rtaEffortCost tau == cumCost }
@-}
telemetryAggregateConsistentToNumericTraceConsistent :: Rational -> Rational -> RuntimeTelemetryAggregate -> ()
telemetryAggregateConsistentToNumericTraceConsistent _ _ _ = ()

-- | 6. Twin of @telemetrySchemaConsistent_policyUtility_eq@.
{-@ telemetrySchemaConsistentPolicyUtilityEq
      :: aggMI:Rational -> aggCost:Rational
      -> cumMI:{Rational | aggMI == cumMI}
      -> cumCost:{Rational | aggCost == cumCost}
      -> bitE:{Rational | bitE > 0}
      -> lam:Rational
      -> { traceRecordPolicyUtility aggMI aggCost bitE lam
           == traceRecordPolicyUtility cumMI cumCost bitE lam }
@-}
telemetrySchemaConsistentPolicyUtilityEq
  :: Rational -> Rational -> Rational -> Rational -> Rational -> Rational -> ()
telemetrySchemaConsistentPolicyUtilityEq _ _ _ _ _ _ = ()

-- | 7. Twin of @telemetryAggregateConsistent_policyUtility_eq@.
{-@ telemetryAggregateConsistentPolicyUtilityEq
      :: cumMI:Rational -> cumCost:Rational
      -> tau:{RuntimeTelemetryAggregate | runtimeTelemetryAggregateConsistent tau cumMI cumCost}
      -> bitE:{Rational | bitE > 0}
      -> lam:Rational
      -> { traceRecordPolicyUtility (rtaTrajMI tau) (rtaEffortCost tau) bitE lam
           == traceRecordPolicyUtility cumMI cumCost bitE lam }
@-}
telemetryAggregateConsistentPolicyUtilityEq
  :: Rational -> Rational -> RuntimeTelemetryAggregate -> Rational -> Rational -> ()
telemetryAggregateConsistentPolicyUtilityEq _ _ _ _ _ = ()

-- | 8. Twin of @ofRollout_schemaConsistent@.
{-@ ofRolloutSchemaConsistent
      :: rMI:Rational -> rCost:Rational
      -> { runtimeTelemetrySchemaConsistentAt (RuntimeTelemetryStep rMI rCost) rMI rCost }
@-}
ofRolloutSchemaConsistent :: Rational -> Rational -> ()
ofRolloutSchemaConsistent _ _ = ()

-- | 9. Twin of @RuntimeTelemetryAggregate.ofRollout_aggregateConsistent@.
{-@ ofRolloutAggregateConsistent
      :: cumMI:Rational -> cumCost:Rational
      -> { runtimeTelemetryAggregateConsistent (RuntimeTelemetryAggregate cumMI cumCost) cumMI cumCost }
@-}
ofRolloutAggregateConsistent :: Rational -> Rational -> ()
ofRolloutAggregateConsistent _ _ = ()

-- | 10. Twin of @telemetrySchemaConsistent_wellFormed@.
{-@ telemetrySchemaConsistentWellFormed
      :: ln2:{Rational | 0 <= ln2}
      -> bitE:{Rational | 0 <= bitE}
      -> rMI:{Rational | 0 <= rMI && rMI <= ln2}
      -> rCost:{Rational | 0 <= rCost && rCost <= bitE}
      -> st:{RuntimeTelemetryStep | runtimeTelemetrySchemaConsistentAt st rMI rCost}
      -> { runtimeTelemetrySchemaWellFormedAt st ln2 bitE }
@-}
telemetrySchemaConsistentWellFormed
  :: Rational -> Rational -> Rational -> Rational -> RuntimeTelemetryStep -> ()
telemetrySchemaConsistentWellFormed _ _ _ _ _ = ()

-- | 11. Twin of @ofRollout_schemaWellFormed@.
{-@ ofRolloutSchemaWellFormed
      :: ln2:{Rational | 0 <= ln2}
      -> bitE:{Rational | 0 <= bitE}
      -> rMI:{Rational | 0 <= rMI && rMI <= ln2}
      -> rCost:{Rational | 0 <= rCost && rCost <= bitE}
      -> { runtimeTelemetrySchemaWellFormedAt (RuntimeTelemetryStep rMI rCost) ln2 bitE }
@-}
ofRolloutSchemaWellFormed :: Rational -> Rational -> Rational -> Rational -> ()
ofRolloutSchemaWellFormed _ _ _ _ = ()

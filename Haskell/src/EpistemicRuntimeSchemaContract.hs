-- SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar
-- SPDX-License-Identifier: Apache-2.0
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple"        @-}

-- | UMST-Formal-Double-Slit — EpistemicRuntimeSchemaContract (LiquidHaskell twin).
-- Mirrors @Lean/EpistemicRuntimeSchemaContract.lean@ with machine-checked
-- LiquidHaskell refinements across all 8 schema-contract theorems and both
-- consistency/well-formedness predicates.
module EpistemicRuntimeSchemaContract
  ( EmittedStepRecord (..)
  , NumericTraceRecord (..)
  , esStepMI
  , esStepCost
  , esConfidence
  , ntAggMI
  , ntAggCost
  , sumFirst
  , perStepMIOf
  , perStepCostOf
  , toNumericTraceRecord
  , ofRolloutStep
  , emittedStepWellFormed
  , emittedStepRolloutConsistent
  , traceRecordPolicyUtility
  , policyUtility
  , emittedTraceWellFormedAt
  , emittedTraceRolloutConsistentAt
  , emittedRolloutConsistentToPerStepConsistent
  , emittedRolloutConsistentToAggregateConsistent
  , emittedRolloutConsistentToNumericTraceConsistent
  , emittedRolloutConsistentPolicyUtilityEq
  , ofRolloutRolloutConsistent
  , ofRolloutWellFormed
  , ofRolloutNumericTraceConsistent
  , ofRolloutPolicyUtilityEq
  ) where

data EmittedStepRecord = EmittedStepRecord Int Int Bool Int
  deriving (Eq, Show)

data NumericTraceRecord = NumericTraceRecord Int Int
  deriving (Eq, Show)

{-@ reflect esStepMI @-}
esStepMI :: EmittedStepRecord -> Int
esStepMI (EmittedStepRecord mi _ _ _) = mi

{-@ reflect esStepCost @-}
esStepCost :: EmittedStepRecord -> Int
esStepCost (EmittedStepRecord _ cost _ _) = cost

{-@ reflect esConfidence @-}
esConfidence :: EmittedStepRecord -> Int
esConfidence (EmittedStepRecord _ _ _ conf) = conf

{-@ reflect ntAggMI @-}
ntAggMI :: NumericTraceRecord -> Int
ntAggMI (NumericTraceRecord aggMI _) = aggMI

{-@ reflect ntAggCost @-}
ntAggCost :: NumericTraceRecord -> Int
ntAggCost (NumericTraceRecord _ aggCost) = aggCost

{-@ reflect sumFirst @-}
{-@ sumFirst :: (Int -> Int) -> n:{ v:Int | v >= 0 } -> Int / [n] @-}
sumFirst :: (Int -> Int) -> Int -> Int
sumFirst f n
  | n <= 0    = 0
  | otherwise = sumFirst f (n - 1) + f (n - 1)

{-@ sumFirstExt
      :: f:(Int -> Int)
      -> g:(Int -> Int)
      -> n:{ v:Int | v >= 0 }
      -> (k:{ k:Int | 0 <= k && k < n } -> { f k == g k })
      -> { sumFirst f n == sumFirst g n } / [n] @-}
sumFirstExt :: (Int -> Int) -> (Int -> Int) -> Int -> (Int -> ()) -> ()
sumFirstExt f g n hext
  | n <= 0    = ()
  | otherwise =
      case sumFirstExt f g (n - 1) (\k -> hext k) of
        () -> hext (n - 1)

{-@ reflect perStepMIOf @-}
perStepMIOf :: (Int -> EmittedStepRecord) -> Int -> Int
perStepMIOf tau k = esStepMI (tau k)

{-@ reflect perStepCostOf @-}
perStepCostOf :: (Int -> EmittedStepRecord) -> Int -> Int
perStepCostOf tau k = esStepCost (tau k)

{-@ reflect toNumericTraceRecord @-}
{-@ toNumericTraceRecord :: n:{ v:Int | v >= 0 } -> (Int -> EmittedStepRecord) -> NumericTraceRecord @-}
toNumericTraceRecord :: Int -> (Int -> EmittedStepRecord) -> NumericTraceRecord
toNumericTraceRecord n tau =
  NumericTraceRecord (sumFirst (perStepMIOf tau) n) (sumFirst (perStepCostOf tau) n)

{-@ reflect ofRolloutStep @-}
ofRolloutStep :: (Int -> Int) -> (Int -> Int) -> Int -> EmittedStepRecord
ofRolloutStep rMI rCost k = EmittedStepRecord (rMI k) (rCost k) True 1

{-@ reflect emittedStepWellFormed @-}
emittedStepWellFormed :: Int -> Int -> EmittedStepRecord -> Bool
emittedStepWellFormed ln2B bitE rec =
  0 <= esStepMI rec
    && esStepMI rec <= ln2B
    && 0 <= esStepCost rec
    && esStepCost rec <= bitE
    && 0 <= esConfidence rec
    && esConfidence rec <= 1

{-@ reflect emittedStepRolloutConsistent @-}
emittedStepRolloutConsistent :: (Int -> Int) -> (Int -> Int) -> Int -> EmittedStepRecord -> Bool
emittedStepRolloutConsistent rMI rCost k rec =
  esStepMI rec == rMI k && esStepCost rec == rCost k

{-@ reflect traceRecordPolicyUtility @-}
traceRecordPolicyUtility :: NumericTraceRecord -> Int -> Int
traceRecordPolicyUtility tr lam = ntAggMI tr - lam * ntAggCost tr

{-@ reflect policyUtility @-}
{-@ policyUtility :: (Int -> Int) -> (Int -> Int) -> n:{ v:Int | v >= 0 } -> Int -> Int @-}
policyUtility :: (Int -> Int) -> (Int -> Int) -> Int -> Int -> Int
policyUtility rMI rCost n lam = sumFirst rMI n - lam * sumFirst rCost n

{-@ reflect emittedTraceWellFormedAt @-}
emittedTraceWellFormedAt :: Int -> Int -> (Int -> EmittedStepRecord) -> Int -> Bool
emittedTraceWellFormedAt ln2B bitE tau k = emittedStepWellFormed ln2B bitE (tau k)

{-@ reflect emittedTraceRolloutConsistentAt @-}
emittedTraceRolloutConsistentAt
  :: (Int -> Int) -> (Int -> Int) -> (Int -> EmittedStepRecord) -> Int -> Bool
emittedTraceRolloutConsistentAt rMI rCost tau k = emittedStepRolloutConsistent rMI rCost k (tau k)

{-@ emittedRolloutConsistentToPerStepConsistent
      :: n:{ v:Int | v >= 0 }
      -> rMI:(Int -> Int)
      -> rCost:(Int -> Int)
      -> tau:(Int -> EmittedStepRecord)
      -> (k:{ k:Int | 0 <= k && k < n } -> { emittedTraceRolloutConsistentAt rMI rCost tau k })
      -> k:{ k:Int | 0 <= k && k < n }
      -> { perStepMIOf tau k == rMI k && perStepCostOf tau k == rCost k } @-}
emittedRolloutConsistentToPerStepConsistent
  :: Int -> (Int -> Int) -> (Int -> Int) -> (Int -> EmittedStepRecord) -> (Int -> ()) -> Int -> ()
emittedRolloutConsistentToPerStepConsistent _ _ _ _ hcons k = hcons k

{-@ emittedRolloutConsistentToAggregateConsistent
      :: n:{ v:Int | v >= 0 }
      -> rMI:(Int -> Int)
      -> rCost:(Int -> Int)
      -> tau:(Int -> EmittedStepRecord)
      -> (k:{ k:Int | 0 <= k && k < n } -> { emittedTraceRolloutConsistentAt rMI rCost tau k })
      -> { sumFirst (perStepMIOf tau) n == sumFirst rMI n
           && sumFirst (perStepCostOf tau) n == sumFirst rCost n } @-}
emittedRolloutConsistentToAggregateConsistent
  :: Int -> (Int -> Int) -> (Int -> Int) -> (Int -> EmittedStepRecord) -> (Int -> ()) -> ()
emittedRolloutConsistentToAggregateConsistent n rMI rCost tau hcons =
  case sumFirstExt (perStepMIOf tau) rMI n
         (\k -> emittedRolloutConsistentToPerStepConsistent n rMI rCost tau hcons k) of
    () -> sumFirstExt (perStepCostOf tau) rCost n
            (\k -> emittedRolloutConsistentToPerStepConsistent n rMI rCost tau hcons k)

{-@ emittedRolloutConsistentToNumericTraceConsistent
      :: n:{ v:Int | v >= 0 }
      -> rMI:(Int -> Int)
      -> rCost:(Int -> Int)
      -> tau:(Int -> EmittedStepRecord)
      -> (k:{ k:Int | 0 <= k && k < n } -> { emittedTraceRolloutConsistentAt rMI rCost tau k })
      -> { ntAggMI (toNumericTraceRecord n tau) == sumFirst rMI n
           && ntAggCost (toNumericTraceRecord n tau) == sumFirst rCost n } @-}
emittedRolloutConsistentToNumericTraceConsistent
  :: Int -> (Int -> Int) -> (Int -> Int) -> (Int -> EmittedStepRecord) -> (Int -> ()) -> ()
emittedRolloutConsistentToNumericTraceConsistent n rMI rCost tau hcons =
  emittedRolloutConsistentToAggregateConsistent n rMI rCost tau hcons

{-@ emittedRolloutConsistentPolicyUtilityEq
      :: n:{ v:Int | v >= 0 }
      -> rMI:(Int -> Int)
      -> rCost:(Int -> Int)
      -> tau:(Int -> EmittedStepRecord)
      -> lam:Int
      -> (k:{ k:Int | 0 <= k && k < n } -> { emittedTraceRolloutConsistentAt rMI rCost tau k })
      -> { traceRecordPolicyUtility (toNumericTraceRecord n tau) lam
             == policyUtility rMI rCost n lam } @-}
emittedRolloutConsistentPolicyUtilityEq
  :: Int -> (Int -> Int) -> (Int -> Int) -> (Int -> EmittedStepRecord) -> Int -> (Int -> ()) -> ()
emittedRolloutConsistentPolicyUtilityEq n rMI rCost tau _ hcons =
  emittedRolloutConsistentToNumericTraceConsistent n rMI rCost tau hcons

{-@ ofRolloutRolloutConsistent
      :: rMI:(Int -> Int)
      -> rCost:(Int -> Int)
      -> k:Int
      -> { emittedTraceRolloutConsistentAt rMI rCost (ofRolloutStep rMI rCost) k } @-}
ofRolloutRolloutConsistent :: (Int -> Int) -> (Int -> Int) -> Int -> ()
ofRolloutRolloutConsistent _ _ _ = ()

{-@ ofRolloutWellFormed
      :: ln2B:Int
      -> bitE:Int
      -> rMI:(k:Int -> { v:Int | 0 <= v && v <= ln2B })
      -> rCost:(k:Int -> { v:Int | 0 <= v && v <= bitE })
      -> k:Int
      -> { emittedTraceWellFormedAt ln2B bitE (ofRolloutStep rMI rCost) k } @-}
ofRolloutWellFormed :: Int -> Int -> (Int -> Int) -> (Int -> Int) -> Int -> ()
ofRolloutWellFormed _ _ rMI rCost k =
  case (rMI k, rCost k) of
    (_, _) -> ()

{-@ ofRolloutNumericTraceConsistent
      :: n:{ v:Int | v >= 0 }
      -> rMI:(Int -> Int)
      -> rCost:(Int -> Int)
      -> { ntAggMI (toNumericTraceRecord n (ofRolloutStep rMI rCost)) == sumFirst rMI n
           && ntAggCost (toNumericTraceRecord n (ofRolloutStep rMI rCost)) == sumFirst rCost n } @-}
ofRolloutNumericTraceConsistent :: Int -> (Int -> Int) -> (Int -> Int) -> ()
ofRolloutNumericTraceConsistent n rMI rCost =
  emittedRolloutConsistentToNumericTraceConsistent
    n rMI rCost (ofRolloutStep rMI rCost)
    (\k -> ofRolloutRolloutConsistent rMI rCost k)

{-@ ofRolloutPolicyUtilityEq
      :: n:{ v:Int | v >= 0 }
      -> rMI:(Int -> Int)
      -> rCost:(Int -> Int)
      -> lam:Int
      -> { traceRecordPolicyUtility (toNumericTraceRecord n (ofRolloutStep rMI rCost)) lam
             == policyUtility rMI rCost n lam } @-}
ofRolloutPolicyUtilityEq :: Int -> (Int -> Int) -> (Int -> Int) -> Int -> ()
ofRolloutPolicyUtilityEq n rMI rCost lam =
  emittedRolloutConsistentPolicyUtilityEq
    n rMI rCost (ofRolloutStep rMI rCost) lam
    (\k -> ofRolloutRolloutConsistent rMI rCost k)

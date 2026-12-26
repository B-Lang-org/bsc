{-# LANGUAGE BangPatterns, CPP #-}
-- A Data.Map lookup that, on a miss, lets the insert of the same key follow
-- the lookup's path instead of comparing the key again.
module MapTurns(Found(..), lookupTurns, insertTurns) where

import Warmup ()
import qualified Data.Map.Strict as M

-- The replay reads the constructors and the balance functions of
-- Data.Map.Internal, so it is compiled only for the containers versions it
-- was tested with (0.6.7 through 0.8).  With any other version this module
-- imports no internal name: lookupTurns is M.lookup and insertTurns is
-- M.insert.  util/bluehs/tests/map-turns.hs is the test to run before the
-- range is widened.
#if MIN_VERSION_containers(0,6,7) && !MIN_VERSION_containers(0,8,1)
#define MAPTURNS_REPLAY 1
#endif

#ifdef MAPTURNS_REPLAY
import Data.Bits(finiteBitSize, setBit, testBit)
import qualified Data.Map.Internal as MI
#endif

-- The value at the key, or the turns the descent took (bit d set: right
-- at depth d) and the depth of the Tip it reached.  A Missing describes a
-- path in the one map that was searched, for the one key that was searched
-- for; it means nothing for another map or another key.
data Found a = Found a | Missing !Word !Int

#ifdef MAPTURNS_REPLAY

-- M.lookup, which compares the key with the same nodes in the same order,
-- and also returns its turns on a miss.  Inlined, so that the caller's case
-- on the result moves into the loop and no Found or Missing is allocated.
-- From the depth where the Word is full, setBit records nothing more;
-- insertTurns does not read the turns of a miss that deep.
lookupTurns :: Ord k => k -> M.Map k a -> Found a
lookupTurns !k = go 0 0
  where go !turns !d MI.Tip = Missing turns d
        go !turns !d (MI.Bin _ ky y l r) =
          case compare k ky of
            LT -> go turns (d + 1) l
            GT -> go (setBit turns d) (d + 1) r
            EQ -> Found y
{-# INLINE lookupTurns #-}

-- Data.Map.Strict.insert k x m, given the turns of lookupTurns k m's miss,
-- which forced k and made the comparisons: it builds the same tree without
-- them, with the balanceL and balanceR calls that Strict.insert makes.
-- The caller must pass the turns and the depth of a miss of this key in
-- this map.  Nothing here can check that, and a path of another key or map
-- gives a map that is out of order.  From the depth where the turns no
-- longer fit a Word (64, or 32 where a Word has 32 bits), it is M.insert.
insertTurns :: Ord k => Word -> Int -> k -> a -> M.Map k a -> M.Map k a
insertTurns !turns !depth k x m
  | depth >= finiteBitSize turns = M.insert k x m
  | otherwise = go 0 m
  where go !_ MI.Tip = x `seq` MI.singleton k x
        go !d (MI.Bin _ ky y l r)
          | testBit turns d = MI.balanceR ky y l (go (d + 1) r)
          | otherwise       = MI.balanceL ky y (go (d + 1) l) r
{-# INLINABLE insertTurns #-}

#else

lookupTurns :: Ord k => k -> M.Map k a -> Found a
lookupTurns k m = maybe (Missing 0 0) Found (M.lookup k m)
{-# INLINE lookupTurns #-}

insertTurns :: Ord k => Word -> Int -> k -> a -> M.Map k a -> M.Map k a
insertTurns _ _ = M.insert
{-# INLINE insertTurns #-}

#endif

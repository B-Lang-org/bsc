-- RestoreReject.hs MODE: one restore scenario per fresh process.
--   invalid      invalid snapshots are rejected, each with the message that
--                snapshotProblem gives, and change nothing; a valid one then
--                restores, and a second restore is rejected
--   late         a restore after a string is interned is rejected
--   empty        an empty snapshot restores and changes nothing, so another
--                restore may follow it
--   generated    generated spellings restore as generated entries: every way
--                of interning one finds its entry, and a string interned
--                after the restore follows every restored entry
--   lazycount    a snapshot whose internNextId interns a string when it is
--                evaluated is rejected, and none of its entries is restored
--   lazyentry    the same for a snapshot whose entry interns a string
--   spellings    spellings with NUL, surrogates and code points up to
--                U+10FFFF restore as they are
--   grow         a snapshot larger than the first table restores, and the
--                table grows after it
--   interrupted  a restore that is stopped part way changes nothing, and
--                can be tried again; how often an allocation limit stops
--                it varies with the compiler that built the library and
--                from run to run
import Control.Exception(AllocationLimitExceeded(..), ErrorCall, evaluate,
                         finally, try)
import Control.Monad(forM_, unless)
import Data.Either(isLeft, isRight)
import Data.Int(Int64)
import System.Environment(getArgs)
import System.Exit(exitFailure)
import System.Mem(disableAllocationLimit, enableAllocationLimit,
                  setAllocationCounter)

import SpeedyString(InternSnapshot(..), fromEnumName, fromString, internCount,
                    restoreInternState, snapshotInternState, snapshotProblem,
                    sstringId, toString)
import qualified SpeedyString as S

main :: IO ()
main = do
    args <- getArgs
    case args of
      ["invalid"] -> do
        forM_ invalid $ \(snap, message) -> do
          r <- restoreInternState snap
          refused ("invalid snapshot " ++ show snap) message r
          check "snapshotProblem gives the same message"
                (snapshotProblem snap == Just message)
          untouched
        let throwing = InternSnapshot 2 [(0, "a"), (1, 'b' : error "boom")]
        r <- try (restoreInternState throwing)
        check "a snapshot holding an error throws"
              (isLeft (r :: Either ErrorCall (Either String ())))
        untouched
        ok <- restoreInternState sample
        check "the table restores" (ok == Right ())
        let ss = map (fromString . snd) (internEntries sample)
        check "in snapshot order, not spelling order"
              (map sstringId ss == [0 .. 3])
        again <- restoreInternState sample
        refused "second restore" (late 4) again
        after <- snapshotInternState
        check "the second restore changes nothing" (after == sample)
      ["late"] -> do
        _ <- evaluate (fromString "early")
        r <- restoreInternState sample
        refused "late restore" (late 1) r
        after <- snapshotInternState
        check "the table still holds only that string"
              (after == InternSnapshot 1 [(0, "early")])
      ["empty"] -> do
        r <- restoreInternState (InternSnapshot 0 [])
        check "an empty snapshot restores" (isRight r)
        untouched
        again <- restoreInternState (InternSnapshot 0 [])
        check "a second empty snapshot restores" (isRight again)
        untouched
        full <- restoreInternState sample
        check "a snapshot restores after an empty one" (isRight full)
        after <- snapshotInternState
        check "the table is that snapshot" (after == sample)
      ["generated"] -> do
        let spellings = ["a", "_tctyvar5", "_tcdict2", "_tctyvar05", "__i7",
                         "__j0", "__i07", "b"]
            snap = InternSnapshot 8 (zip [0 ..] spellings)
        r <- restoreInternState snap
        check "generated spellings restore" (r == Right ())
        check "each spelling is its entry"
              (map (sstringId . fromString) spellings == [0 .. 7])
        check "a generated name is its entry"
              (sstringId (fromEnumName "tctyvar" 5) == 1 &&
               sstringId (fromEnumName "tcdict" 2) == 2 &&
               sstringId (fromEnumName "_i" 7) == 4 &&
               sstringId (fromEnumName "_j" 0) == 5)
        n <- internCount
        check "finding the entries adds none" (n == 8)
        c <- evaluate (fromString "c")
        v9 <- evaluate (fromEnumName "tctyvar" 9)
        check "strings interned after the restore follow every restored entry"
              (sstringId c == 8 && sstringId v9 == 9)
        check "a new generated name is spelled out"
              (toString v9 == "_tctyvar9" && fromString "_tctyvar9" == v9)
        pre <- evaluate (fromString "_tctyvar")
        five <- evaluate (fromString "5")
        zero <- evaluate (fromString "0")
        check "joined strings find the restored entries"
              (sstringId (pre S.++ five) == 1 &&
               sstringId (S.concat [pre, zero, five]) == 3)
        after <- snapshotInternState
        check "the snapshot appends newly interned names in order"
              (after == InternSnapshot 13
                          (zip [0 ..] (spellings ++ ["c", "_tctyvar9",
                                                     "_tctyvar", "5", "0"])))
      ["lazycount"] -> do
        let snap = sample { internNextId = fromString "count" `seq` 4 }
        r <- restoreInternState snap
        refused "snapshot whose count interns" (late 1) r
        after <- snapshotInternState
        check "the table holds only the string the count interned"
              (after == InternSnapshot 1 [(0, "count")])
      ["lazyentry"] -> do
        let snap = InternSnapshot 2 [(0, "a"), (1, [fromString "side" `seq` 'b'])]
        r <- restoreInternState snap
        refused "snapshot whose entry interns" (late 1) r
        after <- snapshotInternState
        check "the table holds only the string the entry interned"
              (after == InternSnapshot 1 [(0, "side")])
      ["spellings"] -> do
        let spellings = ["", "\0", "a\0b", "\x7F", "\x80", "\x7FF", "\x800",
                         "\xD7FF", "\xD800", "\xDFFF", "\xD83D\xDE00",
                         "\xE000", "\xFFFF", "\x10000", "\x1F600", "\x10FFFF",
                         "\x2218 and \x1F600"]
            count = length spellings
            snap = InternSnapshot count (zip [0 ..] spellings)
        r <- restoreInternState snap
        check "the spellings restore" (r == Right ())
        after <- snapshotInternState
        check "the snapshot gives them back" (after == snap)
        let ss = map fromString spellings
        check "each spelling is its entry"
              (map sstringId ss == [0 .. count - 1])
        check "each entry has its spelling" (map toString ss == spellings)
        n <- internCount
        check "finding the entries adds none" (n == count)
      ["grow"] -> do
        let count = 140000 :: Int
            spell :: Int -> String
            spell i = case i `mod` 3 of
                        0 -> "_tctyvar" ++ show i
                        1 -> "_tcdict" ++ show (7 * i)
                        _ -> "s" ++ show i
            entries = [(i, spell i) | i <- [0 .. count - 1]]
            snap = InternSnapshot count entries
            found = and [sstringId (fromString s) == i | (i, s) <- entries]
        r <- restoreInternState
               (InternSnapshot count (take (count - 1) entries ++
                                      [(count - 1, spell 2)]))
        refused "repeat at the end of a long snapshot"
                "entry 139999 repeats \"s2\"" r
        untouched
        ok <- restoreInternState snap
        check "a snapshot larger than the first table restores"
              (ok == Right ())
        check "each spelling is its entry" found
        check "a generated name is its entry"
              (and [sstringId (fromEnumName "tctyvar" i) == i
                   | i <- [0, 3 .. count - 1]])
        n <- internCount
        check "finding the entries adds none" (n == count)
        let more = ["t" ++ show i | i <- [0 .. count - 1]]
        ids <- mapM (evaluate . sstringId . fromString) more
        check "new strings follow the restored entries, in order"
              (ids == [count .. 2 * count - 1])
        check "the restored entries are found after the table has grown" found
        after <- snapshotInternState
        check "the snapshot is the restored one and then the new strings"
              (after == InternSnapshot (2 * count)
                          (zip [0 ..] (map snd entries ++ more)))
      ["interrupted"] -> do
        let count = 100000 :: Int
            snap = InternSnapshot count [(i, 'i' : show i) | i <- [0 .. count - 1]]
        -- evaluated here, so that the restore allocates only for its table
        _ <- evaluate (sum [i + sum (map fromEnum s) | (i, s) <- internEntries snap])
        -- allow the restore more and more allocation until it completes
        let attempt :: Int -> Int64 -> IO Int
            attempt stopped limit = do
              setAllocationCounter limit
              enableAllocationLimit
              -- the limit is lifted inside the try, so that an exception
              -- that is due when the restore returns is caught as well
              r <- try (restoreInternState snap
                          `finally` disableAllocationLimit)
              n <- internCount
              case r of
                Right ok -> do
                  check "a restore that runs to its end succeeds"
                        (ok == Right () && n == count)
                  return stopped
                Left AllocationLimitExceeded
                  -- stopped only after the table was replaced
                  | n == count -> return (stopped + 1)
                  | otherwise -> do
                      check "a restore stopped part way changes nothing" (n == 0)
                      untouched
                      attempt (stopped + 1) (limit + limit `div` 8)
        stopped <- attempt 0 65536
        putStrLn ("restore stopped " ++ show stopped ++ " times")
        after <- snapshotInternState
        check "the table is the snapshot" (after == snap)
      _ -> do putStrLn ("FAIL: expected one mode, not " ++ show args)
              exitFailure

sample :: InternSnapshot
sample = InternSnapshot 4 (zip [0 ..] ["z", "_tctyvar3", "a/b", "\x2218"])

-- each with the message of snapshotProblem: the first problem in entry
-- order, and for one entry its position, then its id, then its spelling
invalid :: [(InternSnapshot, String)]
invalid =
    [ (InternSnapshot (-1) [], "internNextId is -1")
    , (InternSnapshot 2 [(0, "a")], "1 entries, but internNextId is 2")
    , (InternSnapshot 1 [(0, "a"), (1, "b")],
       "more than internNextId (1) entries")
    , (InternSnapshot 1 [(0, "a"), (0, "a")],
       "more than internNextId (1) entries")
    , (InternSnapshot 2 [(1, "a"), (0, "b")], "entry 0 has id 1")
    , (InternSnapshot 2 [(0, "a"), (0, "a")], "entry 1 has id 0")
    , (InternSnapshot 2 [(0, "a"), (1, "a")], "entry 1 repeats \"a\"")
    , (InternSnapshot 3 [(0, "a"), (2, "b"), (1, "c")], "entry 1 has id 2")
    , (InternSnapshot 2 [(0, "_tctyvar1"), (1, "_tctyvar1")],
       "entry 1 repeats \"_tctyvar1\"")
    ]

-- the message for a restore into a table that holds n strings
late :: Int -> String
late n = "restore must come before anything is interned, but " ++ show n ++
         " strings are interned"

-- nothing interned
untouched :: IO ()
untouched = do
    n <- internCount
    snap <- snapshotInternState
    check "the table is unchanged" (n == 0 && snap == InternSnapshot 0 [])

refused :: String -> String -> Either String () -> IO ()
refused what message r = do
    report what r
    check (what ++ " is rejected with: " ++ message) (r == Left message)

report :: String -> Either String () -> IO ()
report what r = putStrLn (what ++ ": " ++ either id (const "accepted") r)

check :: String -> Bool -> IO ()
check what ok = unless ok $ do putStrLn ("FAIL: " ++ what)
                               exitFailure

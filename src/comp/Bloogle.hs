module Bloogle(bloogleTypeMatches, bloogleNameMatches) where

import Control.Exception(IOException, try)
import Data.Char(isAlphaNum, isSpace, isUpper)
import Data.List(isPrefixOf)
import System.Exit(ExitCode(..))
import System.Process(readProcessWithExitCode)

-- Queries against bloogle, a Hoogle-like search over the Bluespec
-- libraries, used to decorate diagnostics with suggestions when the
-- user has supplied a database with -bloogle-db.  A missing or failing
-- bloogle executable just yields no suggestions, never an error.
--
-- The queries use the "bloogle search -- <db> <query>" CLI: the query
-- "is:exact <name>" finds the items with exactly that name and a query
-- starting with "::" is a type search, with one plain-text result per
-- output line.
--
-- This module deliberately does not import Error or Flags, so that the
-- error-reporting code in Error.hs can call it without an import cycle.

-- cap on the number of suggestions appended to one diagnostic
maxMatches :: Int
maxMatches = 5

-- approximate matches from a type search; the type is written in the
-- syntax of the database (see "holeTypeQuery" in TypeCheck)
bloogleTypeMatches :: String -> String -> IO [String]
bloogleTypeMatches db t = do
    ls <- bloogleSearch db (":: " ++ t)
    return (take maxMatches ls)

-- The items named exactly "v", which is a name as a message prints it.
-- For a qualified name ("Pkg.name", or "Pkg::name" in BSV) the search
-- also returns the items of the packages whose name starts with "Pkg",
-- so only the lines of that package are kept.
bloogleNameMatches :: String -> String -> IO [String]
bloogleNameMatches db v = do
    let (query, keep) =
            case span isIdChar v of
              (pkg@(c:_), '.':base@(_:_))
                  | isUpper c -> (pkg ++ "." ++ base, inPackage pkg)
              (pkg@(c:_), ':':':':base@(_:_))
                  | isUpper c -> (pkg ++ "." ++ base, inPackage pkg)
              _ -> (v, const True)
        isIdChar c = isAlphaNum c || c == '_'
        -- a result line starts with the package of the item
        inPackage pkg l = take 1 (words l) == [pkg]
    ls <- bloogleSearch db ("is:exact " ++ query)
    return (take maxMatches (filter keep ls))

-- run "bloogle search -- <db> <query>" and return the result lines
bloogleSearch :: String -> String -> IO [String]
bloogleSearch db query = do
    -- "--" ends the options, so the path and the query are never read
    -- as options of the program
    r <- try (readProcessWithExitCode "bloogle" ["search", "--", db, query] "")
    -- Only a failure to run the program or to read its output means
    -- "no suggestions".  Other exceptions are not caught, so that an
    -- interrupt of the compiler still stops it.
    case (r :: Either IOException (ExitCode, String, String)) of
      Right (ExitSuccess, out, _) -> return (filter isResultLine (lines out))
      _ -> return []

-- keep the "Module name :: type" lines, dropping blank lines, notes
-- like "-- plus more results not shown", and "No results found"
isResultLine :: String -> Bool
isResultLine l =
    let l' = dropWhile isSpace l
    in  not (null l') &&
        not ("--" `isPrefixOf` l') &&
        not ("No results" `isPrefixOf` l')

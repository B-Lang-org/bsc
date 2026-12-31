-- IdReaders.hs: the questions asked of an Id's spelling.
-- foldrIdString is compared with foldr on getIdString, and mkQId,
-- getIdFStringP, cVar, cTCon and toPrim are asked about names of each
-- shape they tell apart: empty, digits, a leading digit, a quoted string,
-- a system task, "->" and a primitive.  foldrIdString and toPrim intern
-- nothing.
import Control.Exception(evaluate)
import Control.Monad(forM_, unless)
import System.Exit(exitFailure)

import CSyntax(CExpr(..), cVar)
import CType(CType, Type(..), TyCon(..), cTCon)
import FStringCompat
import Id
import Position(noPosition)
import Prim(PrimOp(..), toPrim)
import SpeedyString(internCount)

main :: IO ()
main = do
    -- the names are interned before they are asked about
    forM_ ids $ \i ->
      evaluate (getIdBase i == getIdBase i && getIdQual i == getIdQual i)
    n0 <- internCount
    forM_ ids $ \i -> do
      let s = getIdString i
          what = show (getFString (getIdQual i), getIdBaseString i)
      check (what ++ ": foldrIdString (:) []") (foldrIdString (:) [] i == s)
      check (what ++ ": foldrIdString stops when the function does")
            (foldrIdString (\c _ -> [c]) [] i == take 1 s)
      check (what ++ ": counting leading underscores")
            (foldrIdString (\c r -> if c == '_' then 1 + r else 0) (0 :: Integer) i
               == toInteger (length (takeWhile (== '_') s)))
    n1 <- internCount
    check "foldrIdString interns nothing" (n1 == n0)
    -- mkQId keeps the qualifier unless the name is empty or starts with a digit
    forM_ bases $ \b -> do
      let i = mkQId noPosition (mkFString "Pkg") (mkFString b)
          bare = null b || digitFirst b
      check (show b ++ ": mkQId's qualifier")
            (getFString (getIdQual i) == (if bare then "" else "Pkg"))
      check (show b ++ ": mkQId's name") (getIdBaseString i == b)
      -- getIdFStringP gives the name alone for "->" and for a leading digit
      let q = setIdQualString (mkId noPosition (mkFString b)) "Pkg"
          alone = b == "->" || digitFirst b
      check (show b ++ ": getIdFStringP")
            (getFString (getIdFStringP q) == (if alone then b else "Pkg." ++ b))
    -- cVar makes a system task call of $ and a letter
    forM_ bases $ \b -> do
      let task = case b of
                   ('$' : c : _) -> c `elem` (['a' .. 'z'] ++ ['A' .. 'Z'])
                   _ -> False
      check (show b ++ ": cVar")
            (case cVar (mkId noPosition (mkFString b)) of
               CTaskApply (CVar _) [] -> task
               CVar _ -> not task
               _ -> False)
    -- cTCon makes a number of digits, a string of a quoted string
    check "cTCon of digits" (isNum 12345 (cTCon (name "12345")))
    check "cTCon of 0" (isNum 0 (cTCon (name "0")))
    check "cTCon of a quoted string" (isStr "a\"b c" (cTCon (name (show "a\"b c"))))
    check "cTCon of an empty quoted string" (isStr "" (cTCon (name "\"\"")))
    forM_ ["a", "Bit", "1a", "a1", "-1", "x\"", "_", "\x661", "$display"] $ \b ->
      check (show b ++ ": cTCon of a name") (isCon (cTCon (name b)))
    check "cTCon of a qualified name"
          (isCon (cTCon (mkQId noPosition (mkFString "Pkg") (mkFString "T"))))
    -- toPrim finds a primitive by its name
    check "toPrim primAdd" (toPrim (name "primAdd") == PrimAdd)
    check "toPrim primBNot" (toPrim (name "primBNot") == PrimBNot)
    check "toPrim primMarkArrayInitialized"
          (toPrim (name "primMarkArrayInitialized") == PrimMarkArrayInitialized)
    check "toPrim primMarkBitArrayInitialized"
          (toPrim (name "primMarkBitArrayInitialized") == PrimMarkArrayInitialized)
    check "toPrim of a qualified name"
          (toPrim (mkQId noPosition (mkFString "Prelude") (mkFString "primSub")) == PrimSub)
    let prims = map name [ "primAdd", "primSetSelPosition", "primMarkArrayInitialized"
                         , "primMarkBitArrayInitialized" ]
    forM_ prims $ \i -> evaluate (getIdBase i == getIdBase i)
    p0 <- internCount
    forM_ prims $ \i -> evaluate (toPrim i)
    p1 <- internCount
    check "toPrim interns nothing" (p1 == p0)
    putStrLn "id readers: ok"
  where
    name = mkId noPosition . mkFString
    isNum n (TCon (TyNum m _)) = m == n
    isNum _ _ = False
    isStr s (TCon (TyStr fs _)) = getFString fs == s
    isStr _ _ = False
    isCon (TCon (TyCon _ _ _)) = True
    isCon _ = False

-- names of each shape, alone and qualified
ids :: [Id]
ids = [ mkId noPosition (mkFString b) | b <- bases ] ++
      [ setIdQualString (mkId noPosition (mkFString b)) q
      | b <- bases, q <- ["Pkg", "_P", "\x3BB"] ] ++
      [ mkId noPosition (enumFString "tctyvar" 7)
      , setIdQualString (mkId noPosition (enumFString "tcdict" 12)) "Pkg" ]

bases :: [String]
bases = [ "", "a", "ab", "_", "__", "___x_", "_1", "0", "12345", "1a", "a1"
        , "\x661", "->", "-", "-x", ">", "$", "$display", "$d", "$1", "$_x", "$$"
        , "\"abc\"", "\"", "x\"", "caf\xE9", "\x1F600", "a\0", "\xD800"
        , "_tctyvar5", "primAdd" ]

digitFirst :: String -> Bool
digitFirst (c : _) = c >= '0' && c <= '9'
digitFirst [] = False

check :: String -> Bool -> IO ()
check what ok = unless ok $ do putStrLn ("FAIL: " ++ what)
                               exitFailure

-- Checks the Builder printers (Pretty.prettyBuilder, PPrint.ppReadableBuilder)
-- against the String printers: the bytes of the Builder must be the UTF-8
-- encoding of the String.  The encoding is done here, by hand, so that the
-- check does not share the Builder's encoder.
--
-- The documents are fixed ones for indentation (each column from 0 to 24,
-- and columns on both sides of 32768, where the block of tabs that the
-- Builder copies indentation from ends), for text outside ASCII (each
-- length of UTF-8 sequence, at its first and last character) and for the
-- empty document; then documents from a small generator, each printed at
-- one of several line widths.  A document with a line at a negative column
-- is counted and not compared: the String printer does not end on it.
-- Three such documents are printed by the Builder alone.
--
-- The last line is a checksum of every String that was compared, so the
-- expected output also holds the layout itself, not only the agreement of
-- the two printers.
module Main (main) where

import Prelude hiding ((<>))

import qualified Data.ByteString.Builder as BB
import qualified Data.ByteString.Lazy as BL
import Data.Bits (shiftR, xor, (.&.), (.|.))
import Data.Char (chr, ord)
import Data.Word (Word64, Word8)
import Numeric (showHex)

import PPrint

-- UTF-8 by hand
utf8 :: String -> [Word8]
utf8 = concatMap (map fromIntegral . enc . ord)
  where enc c | c < 0x80    = [c]
              | c < 0x800   = [0xC0 .|. (c `shiftR` 6), cont c]
              | c < 0x10000 = [0xE0 .|. (c `shiftR` 12), cont (c `shiftR` 6), cont c]
              | otherwise   = [0xF0 .|. (c `shiftR` 18), cont (c `shiftR` 12),
                               cont (c `shiftR` 6), cont c]
        cont c = 0x80 .|. (c .&. 0x3F)

-- No document here prints this many characters.  A text is cut off there,
-- so that a printer that does not end is counted as different.
limit :: Int
limit = 200000

bytes :: BB.Builder -> [Word8]
bytes = take (4 * limit) . BL.unpack . BB.toLazyByteString

chars :: String -> [Word8]
chars = utf8 . take limit

-- equal, different, skipped, bytes compared, checksum (FNV-1a)
data Tally = Tally !Int !Int !Int !Int !Word64

start :: Tally -> Tally
start (Tally _ _ _ n h) = Tally 0 0 0 n h

report :: String -> Tally -> IO ()
report what (Tally e d s _ _) =
    putStrLn (what ++ ": " ++ show e ++ " equal, " ++ show d ++ " different" ++
              (if s == 0 then "" else ", " ++ show s ++ " at a negative column"))

compared :: [Word8] -> [Word8] -> Tally -> Tally
compared want got (Tally e d s n h)
    | want == got = Tally (e + 1) d s n' h'
    | otherwise   = Tally e (d + 1) s n' h'
  where n' = n + length want
        h' = go h want
        go x [] = x
        go x (b : bs) = let x' = (x `xor` fromIntegral b) * 0x100000001B3
                        in x' `seq` go x' bs

skipped :: Tally -> Tally
skipped (Tally e d s n h) = Tally e d (s + 1) n h

-- The smallest column at which the layout starts a line
minColumn :: Mode -> Int -> Float -> Doc -> Int
minColumn mode w r d =
    minimum (0 : take limit (fullRenderWith mode w r (\_ ks -> ks) (:) [] d))

page :: (Int, Int) -> Doc -> Tally -> Tally
page (w, m) d t
    | minColumn PageMode w (toEnum w / toEnum m) d < 0 = skipped t
    | otherwise = compared (chars (pretty w m d)) (bytes (prettyBuilder w m d)) t

-- fullRenderWith in every mode, with a String indentation written here,
-- against fullRender
modes :: Doc -> Tally -> Tally
modes d t0 = foldl one t0 [PageMode, ZigZagMode, LeftMode, OneLineMode]
  where one t mode
            | minColumn mode 60 1.5 d < 0 = skipped t
            | otherwise = compared (chars (fullRender mode 60 1.5 str "$" d))
                              (chars (fullRenderWith mode 60 1.5 str ind "$" d)) t
        str (Chr c) s = c : s
        str (Str a) s = a ++ s
        str (PStr a) s = a ++ s
        ind k s = replicate (k `quot` 8) '\t' ++ replicate (k `rem` 8) ' ' ++ s

fixed :: [Doc]
fixed =
    [ empty, text "", text "x", char 'x', ptext "x" ] ++
    [ nest k (text "x" $+$ nest 3 (text "y")) | k <- [0 .. 24] ] ++
    [ nest k (text "x" $+$ nest 3 (text "y"))
    | k <- [32759 .. 32777] ++ [65536 + 13, 3 * 32768 + 5] ] ++
    [ f [c] | c <- edges, f <- [text, ptext] ] ++ [ char c | c <- edges ] ++
    [ text edges <+> ptext edges $$ nest 9 (char '\x20AC' <> text edges) ]
  where edges = map chr [0x01, 0x7F, 0x80, 0x7FF, 0x800, 0xD7FF, 0xE000, 0xFFFD,
                         0xFFFF, 0x10000, 0x1D518, 0x10FFFF]

negative :: [Doc]
negative =
    [ parens (nest 2 (text "a") $$ text "b")
    , text "a" $$ nest (-4) (text "b")
    , nest (-1) (text "x" $+$ nest 9 (text "y")) ]

-- A generator of documents (splitmix64)
type Seed = Word64

next :: Seed -> (Word64, Seed)
next s = (z2 `xor` (z2 `shiftR` 31), s')
  where s' = s + 0x9E3779B97F4A7C15
        z1 = (s' `xor` (s' `shiftR` 30)) * 0xBF58476D1CE4E5B9
        z2 = (z1 `xor` (z1 `shiftR` 27)) * 0x94D049BB133111EB

pick :: Int -> Seed -> (Int, Seed)
pick n s = let (w, s') = next s in (fromIntegral (w `mod` fromIntegral n), s')

oneOf :: [a] -> Seed -> (a, Seed)
oneOf xs s = let (i, s') = pick (length xs) s in (xs !! i, s')

alphabet :: String
alphabet = "abcXYZ019_ (){};,=+*/<>&|\"'\\%\t" ++
           map chr [0xE9, 0xDF, 0x20AC, 0x3BB, 0x3042, 0xFFFD, 0x7F, 0xA0, 0x1D518]

genString :: Seed -> (String, Seed)
genString s0 = let (n, s1) = pick 9 s0 in go n s1
  where go :: Int -> Seed -> (String, Seed)
        go 0 s = ("", s)
        go k s = let (c, s') = oneOf alphabet s
                     (r, s'') = go (k - 1) s'
                 in (c : r, s'')

genList :: Int -> Seed -> ([Doc], Seed)
genList depth s0 = let (n, s1) = pick 5 s0 in go n s1
  where go :: Int -> Seed -> ([Doc], Seed)
        go 0 s = ([], s)
        go k s = let (x, s') = gen (depth - 1) s
                     (r, s'') = go (k - 1) s'
                 in (x : r, s'')

gen :: Int -> Seed -> (Doc, Seed)
gen depth s0
    | depth <= 0 = leaf s0
    | otherwise = let (c, s1) = pick 20 s0 in case c of
        0 -> leaf s1
        1 -> leaf s1
        2 -> nested s1
        3 -> nested s1
        4 -> two (<>) s1
        5 -> two (<+>) s1
        6 -> two ($$) s1
        7 -> two ($$) s1
        8 -> two ($+$) s1
        9 -> many sep s1
        10 -> many cat s1
        11 -> many fsep s1
        12 -> many fcat s1
        13 -> many hcat s1
        14 -> many hsep s1
        15 -> many vcat s1
        16 -> many vcat s1
        17 -> let (x, s2) = gen (depth - 1) s1 in (parens x, s2)
        18 -> let (a, s2) = gen (depth - 1) s1
                  (k, s3) = oneOf columns s2
                  (b, s4) = gen (depth - 1) s3
              in (hang a k b, s4)
        _ -> let (a, s2) = leaf s1
                 (xs, s3) = genList depth s2
             in (hsep (punctuate a xs), s3)
  where columns = [0, 1, 2, 2, 2, 4, 8, 9, 16, 17, 100]
        nested s = let (k, s') = oneOf columns s
                       (x, s'') = gen (depth - 1) s'
                   in (nest k x, s'')
        two f s = let (a, s') = gen (depth - 1) s
                      (b, s'') = gen (depth - 1) s'
                  in (f a b, s'')
        many f s = let (xs, s') = genList depth s in (f xs, s')
        leaf s = let (c, s1) = pick 8 s in case c of
                     0 -> (empty, s1)
                     1 -> let (ch, s2) = oneOf alphabet s1 in (char ch, s2)
                     2 -> let (t, s2) = genString s1 in (ptext t, s2)
                     _ -> let (t, s2) = genString s1 in (text t, s2)

generated :: Int -> [Doc]
generated n = go n 2026
  where go :: Int -> Seed -> [Doc]
        go 0 _ = []
        go k s = let (d, s') = gen 5 s in d : go (k - 1) s'

widths :: [(Int, Int)]
widths = [(120, 100), (78, 78), (20, 10), (40, 40), (100000, 100000), (8, 3), (1, 1), (120, 7)]

main :: IO ()
main = do
    let t1 = foldl (\t d -> page (120, 100) d t) (Tally 0 0 0 0 0xCBF29CE484222325) fixed
    report "fixed documents" t1
    let docs = zip (cycle widths) (generated 1500)
        t2 = foldl (\t (w, d) -> page w d t) (start t1) docs
    report "generated documents" t2
    let t3 = foldl (\t (i, (_, d)) -> if i `rem` 5 == (0 :: Int) then modes d t else t)
                   (start t2) (zip [0 ..] docs)
    report "generated documents, each mode" t3
    let rd :: PPrint a => a -> Tally -> Tally
        rd x = compared (chars (ppReadable x)) (bytes (ppReadableBuilder x))
        -- values whose lines end on both sides of the line width
        t4 = foldl (\t n -> rd ([1 .. n], (True, [1 .. n])) t)
                   (rd [[1 .. 100 :: Integer]] (rd [(), ()] (rd (42 :: Integer) (start t3))))
                   [15 .. 35 :: Int]
    report "readable values" t4
    mapM_ (\d -> putStrLn ("negative column: " ++
                           show (map (chr . fromIntegral) (bytes (prettyBuilder 120 100 d)))))
          negative
    let Tally _ _ _ n h = t4
    putStrLn ("bytes compared: " ++ show n ++ ", checksum " ++ showHex h "")

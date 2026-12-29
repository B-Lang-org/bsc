{-# LANGUAGE DeriveDataTypeable #-}
{-# LANGUAGE BangPatterns #-}
module SpeedyString(SString, toString, fromString, fromEnumName,
                    utf8Bytes, fromUtf8,
                    (++), concat, filter,
                    foldrChars, isSuffixOfChars, lookupChars,
                    InternSnapshot(..), snapshotInternState, validSnapshot,
                    snapshotProblem, restoreInternState, internCount,
                    renderInternTable, sstringId) where

import Prelude hiding((++), concat, filter)
import qualified Prelude((++), filter)
import System.IO.Unsafe(unsafePerformIO)
import Data.IORef(atomicWriteIORef)
import Control.DeepSeq(rnf)
import Control.Exception(evaluate)
import Control.Monad(forM_, when)
import Data.Array(Array, listArray)
import Data.Array.Base(unsafeAt, unsafeRead, unsafeWrite)
import Data.Array.IO(IOArray, IOUArray, newArray)
import Data.Bits((.&.), (.|.), shiftL, shiftR, finiteBitSize)
import Data.IORef(IORef, newIORef, readIORef, atomicModifyIORef')
import qualified Data.Set as Set
import qualified Data.ByteString as BS
import qualified Data.ByteString.Unsafe as BSU
import qualified Data.ByteString.Lazy as BL
import qualified Data.ByteString.Builder as BB
import qualified Data.ByteString.Short as SBS
import qualified Data.ByteString.Short.Internal as SBS(unsafeIndex)
import Data.Char(chr, ord, toUpper, isDigit)
import Data.Word(Word8, Word64)
import Data.List(find, foldl', intersperse, isSuffixOf)
import Data.Maybe(isNothing)
import Numeric(showHex)
-- import qualified NotSoSpeedyString
import ErrorUtil (internalError)
import qualified Data.Generics as Generic


data SString = SString !Int -- unique id
   deriving (Generic.Data, Generic.Typeable)

-- The string's id, in [0, number of interned strings): equal ids are
-- equal strings.
sstringId :: SString -> Int
sstringId (SString i) = i

instance Eq SString where
    (SString i) == (SString i') = i == i'

-- note that Ord is not the usual string ordering
instance Ord SString where
    compare (SString i) (SString i') = compare i i'

instance Show SString where
    show = show . toString

-- public

toString :: SString -> String
toString (SString i) = unsafePerformIO $
                       do t <- readIORef table
                          if i < 0 || i >= tNext t then err else spelling t i

-- s is hashed (forcing all of it) before the table is read, because
-- forcing s can intern other strings, even one equal to s
fromString :: String -> SString
fromString s = unsafePerformIO $
               do h <- evaluate (hashStr s)
                  case genKey s of
                    Just k  -> internGen k
                    Nothing -> internPlain h s

-- The spelling "_" ++ str ++ show n, as Id.enumId makes it, without
-- building the String when it is a generated spelling.  n is forced
-- before the table is read, as fromString forces its argument.
fromEnumName :: String -> Int -> SString
fromEnumName str n =
    case enumTag str of
      Just tag | n >= 0 && n < genLimit ->
                   unsafePerformIO (internGen (packGen tag n))
      _ -> fromString ('_' : str Prelude.++ show n)

(++) :: SString -> SString -> SString
s ++ s' = concat [s, s']

-- fromString . concatMap toString, on the packed spellings (see Byte
-- operations)
concat :: [SString] -> SString
concat ss = unsafePerformIO $
            do ps <- partBytes ss
               when (tooLong ps) $
                 internalError "SpeedyString.concat: joined spelling too long"
               let !p = SBS.concat ps
               case genKeyBytes p of
                 Just k  -> internGen k
                 Nothing -> internBytes (hashBytes p) p

filter :: (Char -> Bool) -> SString -> SString
filter pred s = fromString $ Prelude.filter pred (toString s)

-- private

err :: a
err = internalError "SpeedyString: inconsistent representation"

--toNotSoSpeedyString :: SString -> NotSoSpeedyString.SString
--toNotSoSpeedyString speedy = NotSoSpeedyString.fromString (toString speedy)

--fromNotSoSpeedyString :: NotSoSpeedyString.SString -> SString
--fromNotSoSpeedyString not_so_speedy =
--    fromString (NotSoSpeedyString.toString not_so_speedy)

-- Generated spellings: the typechecker's fresh names (_tctyvarN, _tcdictN,
-- _tctempN) and ITransform's CSE names (__iN, __jN), N in canonical
-- decimal, are kept as a key, tag + 8 * N, and spelled out only when asked.
-- Every intern of such a spelling, from enumId or from any String or bytes,
-- goes through the key, so ids are exactly those of interning the String.

-- The most digits of N for which every key is a positive Int: 15 when
-- Int has 64 bits, 8 when it has 32.  A longer N is a plain spelling.
genDigits :: Int
genDigits = if finiteBitSize (0 :: Int) >= 64 then 15 else 8

genLimit :: Int
genLimit = 10 ^ genDigits

packGen :: Int -> Int -> Int
packGen tag n = tag + n `shiftL` 3

-- A name as enumId passes it, without its underscore.  "_i" and "_j" are
-- ITransform's, from the prefixes that bsc.hs gives its two runs.
enumTag :: String -> Maybe Int
enumTag "tctyvar" = Just 1
enumTag "tcdict"  = Just 2
enumTag "tctemp"  = Just 3
enumTag "_i"      = Just 4
enumTag "_j"      = Just 5
enumTag _         = Nothing

genPrefix :: Int -> String
genPrefix 1 = "_tctyvar"
genPrefix 2 = "_tcdict"
genPrefix 3 = "_tctemp"
genPrefix 4 = "__i"
genPrefix 5 = "__j"
genPrefix _ = err

genSpelling :: Int -> String
genSpelling k = genPrefix (k .&. 7) Prelude.++ show (k `shiftR` 3)

genKey :: String -> Maybe Int
genKey ('_':'t':'c':r) =
    case r of
      't':'y':'v':'a':'r':ds -> genNum 1 ds
      'd':'i':'c':'t':ds     -> genNum 2 ds
      't':'e':'m':'p':ds     -> genNum 3 ds
      _                      -> Nothing
genKey ('_':'_':'i':ds) = genNum 4 ds
genKey ('_':'_':'j':ds) = genNum 5 ds
genKey _ = Nothing

genNum :: Int -> String -> Maybe Int
genNum tag "0" = Just (packGen tag 0)
genNum tag ds@(d:_)
  | d /= '0' && length ds <= genDigits && all isDigit ds =
      Just (packGen tag (foldl' (\a c -> a * 10 + (ord c - ord '0')) 0 ds))
genNum _ _ = Nothing

-- internal representation
--
-- Ids are dense, 0 .. tNext - 1.  tKey holds 0 for a plain spelling (kept
-- packed in tStr, see Packed spellings) and the key of a generated one.
-- tSlots is an open-addressed table of (hash or key, id + 1) pairs, 0
-- marking an empty slot.

data Table = Table
    { tNext  :: !Int
    , tCap   :: !Int
    , tStr   :: !(IOArray Int SBS.ShortByteString)
    , tKey   :: !(IOUArray Int Int)
    , tSlots :: !(IOUArray Int Int)
    , tMask  :: !Int
    }

{-# NOINLINE table #-}
table :: IORef Table
table = unsafePerformIO $
        do let cap = 65536
           ss <- newArray (0, cap - 1) SBS.empty
           ks <- newArray (0, cap - 1) 0
           sl <- newArray (0, 4 * cap - 1) 0
           newIORef (Table 0 cap ss ks sl (2 * cap - 1))

spelling :: Table -> Int -> IO String
spelling t i = do k <- unsafeRead (tKey t) i
                  if k == 0 then fmap unpackSpelling (unsafeRead (tStr t) i)
                            else return (genSpelling k)

-- The top bits of the 64-bit product, scaled to the mask + 1 slots.  (Its
-- middle bits put the keys of the names N and N + 7037 in one run of slots.)
slotOf :: Int -> Int -> Int
slotOf mask h = fromIntegral ((hi * fromIntegral (mask + 1)) `shiftR` 32)
  where hi = (fromIntegral h * 0x9E3779B97F4A7C15 :: Word64) `shiftR` 32

-- the id holding the spelling, or the empty slot where it would go
probe :: Table -> Int -> (Int -> IO Bool) -> IO (Either Int Int)
probe t h same = go (slotOf (tMask t) h)
  where go j = do idp <- unsafeRead (tSlots t) (2 * j + 1)
                  if idp == 0 then return (Left j) else do
                    hv <- unsafeRead (tSlots t) (2 * j)
                    hit <- if hv == h then same (idp - 1) else return False
                    if hit then return (Right (idp - 1))
                           else go ((j + 1) .&. tMask t)

findPlain :: Table -> Int -> String -> IO (Either Int Int)
findPlain t h s = probe t h (\i -> do k <- unsafeRead (tKey t) i
                                      if k /= 0 then return False else do
                                        p <- unsafeRead (tStr t) i
                                        return (packs p s))

findGen :: Table -> Int -> IO (Either Int Int)
findGen t k = probe t k (\i -> do k' <- unsafeRead (tKey t) i
                                  return (k' == k))

internPlain :: Int -> String -> IO SString
internPlain h s =
    do t <- readIORef table
       r <- findPlain t h s
       case r of
         Right i -> return (SString i)
         Left j -> insert t j h 0 (packSpelling s)

internGen :: Int -> IO SString
internGen !k =
    do t <- readIORef table
       r <- findGen t k
       case r of
         Right i -> return (SString i)
         Left j -> insert t j k k SBS.empty

-- The one place that changes the table; every change raises tNext.  The
-- arrays are grown as private copies first, so an exception during the
-- growth changes nothing.  The new entry is then written by the update of
-- the table itself, and only if the table is still the one that was
-- searched: the search is part of a thunk, and a thunk that was
-- interrupted and is resumed later holds a table and a slot that are out
-- of date.  An update that is interrupted is finished by the next read of
-- the table, so an entry is never half written.
insert :: Table -> Int -> Int -> Int -> SBS.ShortByteString -> IO SString
insert t j0 h k !s =
    do let i = tNext t
       t1 <- if i < tCap t then return t else growIds t
       (t2, j) <- if 2 * (i + 1) <= tMask t1 then return (t1, j0) else
                    do t' <- growSlots t1
                       e <- probe t' h (\_ -> return False)
                       return (t', either id (const err) e)
       let write = do unsafeWrite (tStr t2) i s
                      unsafeWrite (tKey t2) i k
                      unsafeWrite (tSlots t2) (2 * j) h
                      unsafeWrite (tSlots t2) (2 * j + 1) (i + 1)
                      return t2 { tNext = i + 1 }
       fresh <- atomicModifyIORef' table $ \now ->
                  if tNext now == i then (unsafePerformIO write, True)
                                    else (now, False)
       if fresh then return (SString i)
       else if k == 0 then internBytes h s
       else internGen k

growIds :: Table -> IO Table
growIds t =
    do let cap = tCap t
           cap' = 2 * cap
       ss <- newArray (0, cap' - 1) SBS.empty
       ks <- newArray (0, cap' - 1) 0
       forM_ [0 .. cap - 1] $ \i ->
           do unsafeRead (tStr t) i >>= unsafeWrite ss i
              unsafeRead (tKey t) i >>= unsafeWrite ks i
       return t { tCap = cap', tStr = ss, tKey = ks }

growSlots :: Table -> IO Table
growSlots t =
    do let n = tMask t + 1
           mask' = 2 * n - 1
       sl <- newArray (0, 2 * (mask' + 1) - 1) 0
       let t' = t { tSlots = sl, tMask = mask' }
       forM_ [0 .. n - 1] $ \j ->
           do idp <- unsafeRead (tSlots t) (2 * j + 1)
              if idp == 0 then return () else do
                hv <- unsafeRead (tSlots t) (2 * j)
                r <- probe t' hv (\_ -> return False)
                case r of
                  Left j' -> do unsafeWrite sl (2 * j') hv
                                unsafeWrite sl (2 * j' + 1) idp
                  Right _ -> err
       return t'


-- Packed spellings
--
-- A plain spelling is kept as its Chars' code points in UTF-8's bit
-- layout, surrogates included (three bytes, like any code point below
-- 0x10000) and NUL as a zero byte.  Every String round-trips, and equal
-- bytes are equal Strings.  The GC copies the bytes, not a list; toString
-- decodes a new String each time.

-- Written in one pass of the known length.  The state is the Chars left
-- and how many continuation bytes of the first are still to come.
packSpelling :: String -> SBS.ShortByteString
packSpelling s = fst (SBS.unfoldrN (foldl' (\a c -> a + width (ord c)) 0 s) step (s, 0))
  where
    step :: (String, Int) -> Maybe (Word8, (String, Int))
    step ([], _) = Nothing
    step (cs@(c : rest), k)
      | k > 0 = Just (byte (0x80 .|. (shiftR n (6 * (k - 1)) .&. 0x3F)),
                      (if k == 1 then rest else cs, k - 1))
      | n < 0x80 = Just (byte n, (rest, 0))
      | n < 0x800 = Just (byte (0xC0 .|. shiftR n 6), (cs, 1))
      | n < 0x10000 = Just (byte (0xE0 .|. shiftR n 12), (cs, 2))
      | otherwise = Just (byte (0xF0 .|. shiftR n 18), (cs, 3))
      where n = ord c
    width n | n < 0x80 = 1
            | n < 0x800 = 2
            | n < 0x10000 = 3
            | otherwise = 4 :: Int
    byte :: Int -> Word8
    byte = fromIntegral

-- Built back to front: the whole String, in constant stack.
unpackSpelling :: SBS.ShortByteString -> String
unpackSpelling p = go (SBS.length p) []
  where
    go 0 acc = acc
    go e acc = let s = start (e - 1)
                   !c = toChar (codeAt p s)
               in  go s (c : acc)
    start i = if byteAt p i .&. 0xC0 == 0x80 then start (i - 1) else i
    toChar n = if n < 0x80 then unsafeAt asciiChars n else chr n

-- Whether p packs s, decoding as it goes.
packs :: SBS.ShortByteString -> String -> Bool
packs p = go 0
  where
    n = SBS.length p
    go i [] = i == n
    go i (c : cs) = i < n && codeAt p i == ord c &&
                    go (i + leadWidth (byteAt p i)) cs

-- the length of the code point whose first byte is b
leadWidth :: Int -> Int
leadWidth b | b < 0x80 = 1
            | b < 0xE0 = 2
            | b < 0xF0 = 3
            | otherwise = 4

-- the code point whose bytes start at i
codeAt :: SBS.ShortByteString -> Int -> Int
codeAt p i
    | b < 0x80 = b
    | b < 0xE0 = shiftL (b .&. 0x1F) 6 .|. cont 1
    | b < 0xF0 = shiftL (b .&. 0x0F) 12 .|. shiftL (cont 1) 6 .|. cont 2
    | otherwise = shiftL (b .&. 0x07) 18 .|. shiftL (cont 1) 12 .|.
                  shiftL (cont 2) 6 .|. cont 3
  where b = byteAt p i
        cont k = byteAt p (i + k) .&. 0x3F

-- unchecked: every index read here is inside p, by the encoding
byteAt :: SBS.ShortByteString -> Int -> Int
byteAt p i = fromIntegral (SBS.unsafeIndex p i)

-- shared, so that decoding an ASCII Char allocates no box
asciiChars :: Array Int Char
asciiChars = listArray (0, 0x7F) ['\0' .. '\x7F']


-- Byte operations
--
-- concat (and so ++) joins the parts' packed spellings and interns the
-- result from its bytes, building no String.  Packing is per code point,
-- so the joined bytes pack the joined String, hashBytes gives its hashStr
-- and genKeyBytes its genKey.

-- Each part's bytes, in order, in constant stack.
partBytes :: [SString] -> IO [SBS.ShortByteString]
partBytes = go []
  where go acc l0 =
          do l <- evaluate l0
             case l of
               [] -> return (reverse acc)
               s : ss -> do SString i <- evaluate s
                            t <- readIORef table
                            p <- if i < 0 || i >= tNext t then err
                                                           else bytesOf t i
                            go (p : acc) ss

-- Whether the lengths of the parts add up to more than an Int holds.
-- SBS.concat of bytestring before 0.12 adds them unchecked and then copies
-- the parts into an array of the wrapped length.
tooLong :: [SBS.ShortByteString] -> Bool
tooLong = go 0
  where go !n (p : ps) = let n' = n + SBS.length p in n' < n || go n' ps
        go _ [] = False

bytesOf :: Table -> Int -> IO SBS.ShortByteString
bytesOf t i = do k <- unsafeRead (tKey t) i
                 if k == 0 then unsafeRead (tStr t) i
                           else return (genBytes k)

-- packSpelling (genSpelling k), without building the String
genBytes :: Int -> SBS.ShortByteString
genBytes k = fst (SBS.unfoldrN (lp + nd) step 0)
  where
    tag = k .&. 7
    pre = if tag == 0 || tag > 5 then err else unsafeAt genPrefixes (tag - 1)
    lp = SBS.length pre
    n = k `shiftR` 3
    nd = let go d p = if n < p then d else go (d + 1) (p * 10) in go 1 (10 :: Int)
    step :: Int -> Maybe (Word8, Int)
    step i | i < lp = Just (SBS.unsafeIndex pre i, i + 1)
           | otherwise = Just (fromIntegral (ord '0' + (n `quot` pow10 (lp + nd - 1 - i)) `rem` 10),
                               i + 1)
    pow10 j = unsafeAt powers10 j

genPrefixes :: Array Int SBS.ShortByteString
genPrefixes = listArray (0, 4) (map (packSpelling . genPrefix) [1 .. 5])

-- 10 ^ 0 .. 10 ^ 15: a generated name's number has at most 15 digits
powers10 :: Array Int Int
powers10 = listArray (0, 15) (iterate (* 10) 1)

-- hashStr of the String p packs
hashBytes :: SBS.ShortByteString -> Int
hashBytes p = go 0 0
  where n = SBS.length p
        go i !r | i >= n = r
                | otherwise = go (i + leadWidth (byteAt p i))
                                 (r*16+r+codeAt p i)

-- genKey of the String p packs.  A generated spelling is ASCII, and no
-- other code point packs to an ASCII byte.
genKeyBytes :: SBS.ShortByteString -> Maybe Int
genKeyBytes p
    | n < 4 || byteAt p 0 /= ord '_' = Nothing
    | byteAt p 1 == ord '_' = if byteAt p 2 == ord 'i' then num 4 3
                              else if byteAt p 2 == ord 'j' then num 5 3
                              else Nothing
    | n < 8 || byteAt p 1 /= ord 't' || byteAt p 2 /= ord 'c' = Nothing
    | prefix "tyvar" = num 1 8
    | prefix "dict"  = num 2 7
    | prefix "temp"  = num 3 7
    | otherwise      = Nothing
  where n = SBS.length p
        prefix w = and (zipWith (\j c -> byteAt p j == ord c) [3 ..] w)
        num tag o
          | n - o == 1 && byteAt p o == ord '0' = Just (packGen tag 0)
          | n > o && n - o <= genDigits && byteAt p o /= ord '0' && all isD ds =
              Just (packGen tag (foldl' (\a j -> a * 10 + digit j) 0 ds))
          | otherwise = Nothing
          where ds = [o .. n - 1]
        digit j = byteAt p j - ord '0'
        isD j = digit j >= 0 && digit j <= 9

internBytes :: Int -> SBS.ShortByteString -> IO SString
internBytes h p =
    do t <- readIORef table
       r <- probe t h (\i -> do k <- unsafeRead (tKey t) i
                                if k /= 0 then return False else
                                  fmap (== p) (unsafeRead (tStr t) i))
       case r of
         Right i -> return (SString i)
         Left j -> insert t j h 0 p


-- Reading spellings
--
-- Questions about toString s, answered from s's entry without building the
-- String.  A generated entry answers from genSpelling k, a lazy String of
-- which only the part the question needs is built.

data Entry = Packed !SBS.ShortByteString | Gen !Int

-- toString's table read, without the decoding
entryOf :: SString -> Entry
entryOf (SString i) = unsafePerformIO $
                      do t <- readIORef table
                         if i < 0 || i >= tNext t then err else do
                           k <- unsafeRead (tKey t) i
                           if k == 0 then fmap Packed (unsafeRead (tStr t) i)
                                     else return (Gen k)

-- foldr f z (toString s), decoding each Char only when f demands it.
{-# INLINE foldrChars #-}
foldrChars :: (Char -> b -> b) -> b -> SString -> b
foldrChars f z s =
    case entryOf s of
      Packed p -> let n = SBS.length p
                      go i | i >= n = z
                           | otherwise = f (charAt p i)
                                           (go (i + leadWidth (byteAt p i)))
                  in  go 0
      Gen k -> foldr f z (genSpelling k)

-- isSuffixOf str (toString s): str is compared with the code points that
-- end s, found by stepping back from the end, in constant stack.
isSuffixOfChars :: String -> SString -> Bool
isSuffixOfChars str s =
    case entryOf s of
      Packed p -> let -- the start of the last k code points before e, or -1
                      back :: Int -> Int -> Int
                      back e k | k <= 0 = e
                               | e <= 0 = -1
                               | otherwise = back (codeStart p (e - 1)) (k - 1)
                      go _ [] = True
                      go i (c : cs) = codeAt p i == ord c &&
                                      go (i + leadWidth (byteAt p i)) cs
                      i0 = back (SBS.length p) (length str)
                  in  i0 >= 0 && go i0 str
      Gen k -> isSuffixOf str (genSpelling k)

-- lookup (toString s) tbl, comparing each key with packs.
lookupChars :: [(String, a)] -> SString -> Maybe a
lookupChars tbl s =
    case entryOf s of
      Packed p -> fmap snd (find (packs p . fst) tbl)
      Gen k -> lookup (genSpelling k) tbl

-- the Char whose bytes start at i
charAt :: SBS.ShortByteString -> Int -> Char
charAt p i = let n = codeAt p i
             in  if n < 0x80 then unsafeAt asciiChars n else chr n

-- the start of the code point whose bytes include i
codeStart :: SBS.ShortByteString -> Int -> Int
codeStart p i = if byteAt p i .&. 0xC0 == 0x80 then codeStart p (i - 1) else i

-- UTF-8
--
-- BinData stores a string as Data.Text's UTF-8 encoding of it.  A packed
-- spelling is that encoding unless it holds a surrogate, which Data.Text
-- replaces with U+FFFD.  Well-formed UTF-8 holds no surrogate, so it is
-- the packed spelling of the String decodeUtf8 makes of it, and interning
-- it as concat does gives what fromString of that String gives.

-- encodeUtf8 (pack (toString s)), when that is s's packed spelling.
utf8Bytes :: SString -> Maybe SBS.ShortByteString
utf8Bytes s = if hasSurrogate p then Nothing else Just p
  where p = case entryOf s of
              Packed q -> q
              Gen k -> genBytes k

-- fromString (unpack (decodeUtf8 b)), when b is well-formed UTF-8: b is
-- checked now and interned when the SString is forced.
fromUtf8 :: BS.ByteString -> Maybe SString
fromUtf8 b
    | wellFormedUtf8 b = let !p = SBS.toShort b in Just (internUtf8 p)
    | otherwise = Nothing

internUtf8 :: SBS.ShortByteString -> SString
internUtf8 p = unsafePerformIO $
               case genKeyBytes p of
                 Just k  -> internGen k
                 Nothing -> internBytes (hashBytes p) p

-- 0xED is only ever a lead byte, and a surrogate's next byte is 0xA0 .. 0xBF
hasSurrogate :: SBS.ShortByteString -> Bool
hasSurrogate p = go 0
  where n = SBS.length p
        go i | i + 1 >= n = False
             | byteAt p i == 0xED && byteAt p (i + 1) >= 0xA0 = True
             | otherwise = go (i + 1)

-- The Unicode Standard's Table 3-7: the shortest form of each code point
-- other than a surrogate.
wellFormedUtf8 :: BS.ByteString -> Bool
wellFormedUtf8 b = go 0
  where
    n = BS.length b
    at i = BSU.unsafeIndex b i
    cont i lo hi = i < n && at i >= lo && at i <= hi
    tail2 i = cont i 0x80 0xBF && cont (i + 1) 0x80 0xBF
    go i
      | i >= n = True
      | c < 0x80 = go (i + 1)
      | c < 0xC2 = False
      | c < 0xE0 = cont (i + 1) 0x80 0xBF && go (i + 2)
      | c == 0xE0 = cont (i + 1) 0xA0 0xBF && cont (i + 2) 0x80 0xBF && go (i + 3)
      | c == 0xED = cont (i + 1) 0x80 0x9F && cont (i + 2) 0x80 0xBF && go (i + 3)
      | c < 0xF0 = tail2 (i + 1) && go (i + 3)
      | c == 0xF0 = cont (i + 1) 0x90 0xBF && tail2 (i + 2) && go (i + 4)
      | c < 0xF4 = cont (i + 1) 0x80 0xBF && tail2 (i + 2) && go (i + 4)
      | c == 0xF4 = cont (i + 1) 0x80 0x8F && tail2 (i + 2) && go (i + 4)
      | otherwise = False
      where c = at i


-- string hash function, stolen from FString

hashStr :: String -> Int
hashStr s = f s 0
        where f "" r = r
              f (c:cs) !r = f cs (r*16+r+fromEnum c)


-- Spellings of ids lo .. tNext - 1, in id order.  Built back to front in
-- constant stack: the dump runs in an exit handler under the default -K10m,
-- where a stack overflow cannot be delivered.
spellingsFrom :: Table -> Int -> IO [String]
spellingsFrom t lo = go (tNext t - 1) []
  where go i acc | i < lo = return acc
                 | otherwise = do s <- spelling t i
                                  go (i - 1) (s : acc)


-- A capture contains every spelling, including entries no longer reachable
-- from the scheduled package. Numeric IDs must be preserved: SString's Ord
-- instance compares interned IDs, not string contents.
data InternSnapshot = InternSnapshot
    { internNextId :: Int
    , internEntries :: [(Int, String)]
    } deriving (Eq, Read, Show)

-- Call only once ordinary output has been fully written.  Like the existing
-- interner, this requires a single compiler thread.
snapshotInternState :: IO InternSnapshot
snapshotInternState = do
    t <- readIORef table
    let n = tNext t
    ss <- spellingsFrom t 0
    return (InternSnapshot n (zip [0 ..] ss))

internCount :: IO Int
internCount = fmap tNext (readIORef table)

validSnapshot :: InternSnapshot -> Bool
validSnapshot = isNothing . snapshotProblem

-- Why a snapshot is not valid, if it is not: internNextId must be some
-- n >= 0, the ids 0 .. n - 1 in order, and the spellings distinct.
snapshotProblem :: InternSnapshot -> Maybe String
snapshotProblem (InternSnapshot n entries)
    | n < 0 = Just ("internNextId is " <> show n)
    | otherwise = go 0 Set.empty entries
  where
    go i _ [] | i == n = Nothing
              | otherwise = Just (show i <> " entries, but internNextId is " <>
                                  show n)
    go i seen ((j, s) : es)
        | i >= n = Just ("more than internNextId (" <> show n <> ") entries")
        | j /= i = Just ("entry " <> show i <> " has id " <> show j)
        | Set.member s seen = Just ("entry " <> show i <> " repeats " <> show s)
        | otherwise = go (i + 1) (Set.insert s seen) es

-- Rebuild the table from a snapshot (snapshotInternState) taken in another
-- process, so that SStrings made here compare as they did there.  Snapshot
-- entry i becomes entry i; interning its spelling again returns it.
--
-- Only into an untouched table: before flags are parsed, a .bo or .ba is
-- decoded, or any Id or FString (a CAF included) is forced.  Otherwise, or
-- if the snapshot is not valid (snapshotProblem says why), the result is
-- Left and the table is unchanged; so a second restore is refused unless
-- the first was empty, which changed nothing.  The entries go into a table
-- of their own, which becomes the table in one step when all of them are
-- in it: an exception during the restore leaves the table untouched too,
-- and the restore can be tried again.  Single compiler thread, as for the
-- interner.
restoreInternState :: InternSnapshot -> IO (Either String ())
restoreInternState (InternSnapshot n entries) = do
    evaluate (rnf (n, entries))
    t <- readIORef table
    if tNext t /= 0
      then return (Left ("restore must come before anything is interned, " <>
                         "but " <> show (tNext t) <> " strings are interned"))
      else do
        r <- restoredTable n entries
        case r of
          Left problem -> return (Left problem)
          Right t' -> do when (tNext t' /= 0) (atomicWriteIORef table t')
                         return (Right ())

-- The table that interning the entries in order gives, in arrays of its
-- own, or else the answer of snapshotProblem: a repeated spelling is one
-- that this table already holds.  The arrays have the sizes that insert
-- would have grown them to.
restoredTable :: Int -> [(Int, String)] -> IO (Either String Table)
restoredTable n entries
    | n < 0 = return (Left ("internNextId is " <> show n))
    | otherwise = do
        let len = length entries
            cap = until (>= len) (* 2) 65536
            mask = until (>= 2 * len) (\m -> 2 * m + 1) (2 * 65536 - 1)
        ss <- newArray (0, cap - 1) SBS.empty
        ks <- newArray (0, cap - 1) 0
        sl <- newArray (0, 2 * mask + 1) 0
        let t = Table 0 cap ss ks sl mask
            bad = return . Left
            go i [] | i == n = return (Right t { tNext = n })
                    | otherwise = bad (show i <> " entries, but internNextId is " <> show n)
            go i ((j, s) : es)
                | i >= n = bad ("more than internNextId (" <> show n <> ") entries")
                | j /= i = bad ("entry " <> show i <> " has id " <> show j)
                | otherwise = do
                    let (h, k, kept) = case genKey s of
                                         Just key -> (key, key, SBS.empty)
                                         Nothing  -> (hashStr s, 0, packSpelling s)
                    r <- if k /= 0 then findGen t k else findPlain t h s
                    case r of
                      Right _ -> bad ("entry " <> show i <> " repeats " <> show s)
                      Left slot -> do unsafeWrite sl (2 * slot) h
                                      unsafeWrite sl (2 * slot + 1) (i + 1)
                                      unsafeWrite ss i $! kept
                                      unsafeWrite ks i k
                                      go (i + 1) es
        go (0 :: Int) entries

-- Shaped like aeson's derived encoding, one entry per line, ASCII so that no
-- locale applies.  JSON reads a high then a low surrogate as one code point.
--
-- One pass, a batch of entries at a time: a snapshot of the table holds
-- its spellings undecoded, and a batch is checked and written out before
-- the next one is decoded.  Constant stack, as for spellingsFrom.
renderInternTable :: InternSnapshot -> Either String BL.ByteString
renderInternTable (InternSnapshot n entries) = go [bytes header] entries
  where
    go done [] = Right (BL.fromChunks (reverse (bytes (BB.string7 "\n]}\n") : done)))
    go done es =
        case [ (i, h, l) | (i, s) <- batch, (h, l) <- zip s (drop 1 s),
                           h >= '\xD800' && h <= '\xDBFF',
                           l >= '\xDC00' && l <= '\xDFFF' ] of
          (i, h, l) : _ ->
              Left ("entry " <> show i <> " holds " <> codePoint h <> " then " <>
                    codePoint l <> ", which JSON would read as " <>
                    codePoint (chr (0x10000 + (ord h - 0xD800) * 0x400 +
                                    (ord l - 0xDC00))))
          [] -> let !chunk = bytes (comma <> mconcat (intersperse (BB.char7 ',')
                                                                  (map entry batch)))
                in go (chunk : done) rest
      where (batch, rest) = splitAt 512 es
            -- every entry but the first of the table follows a comma
            comma = case done of
                      [_] -> mempty
                      _   -> BB.char7 ','
    header = BB.string7 "{\"internNextId\":" <> BB.intDec n <>
             BB.string7 ",\"internEntries\":["
    entry (i, s) = BB.string7 "\n[" <> BB.intDec i <> BB.char7 ',' <>
                   jsonString s <> BB.char7 ']'
    bytes = BL.toStrict . BB.toLazyByteString
    codePoint c = "U+" <> map toUpper (showHex (ord c) "")

-- Control characters as aeson writes them.  A surrogate Char (from a non-UTF-8
-- file name or a \x escape) gets its own escape, which aeson's decoder rejects.
jsonString :: String -> BB.Builder
jsonString s = BB.char7 '"' <> foldMap escape s <> BB.char7 '"'
  where
    escape '"' = BB.string7 "\\\""
    escape '\\' = BB.string7 "\\\\"
    escape '\n' = BB.string7 "\\n"
    escape '\r' = BB.string7 "\\r"
    escape '\t' = BB.string7 "\\t"
    escape c
      | c >= ' ' && c < '\DEL' = BB.char7 c
      | n > 0xFFFF =
          unit (0xD800 + m `div` 0x400) <> unit (0xDC00 + m `mod` 0x400)
      | otherwise = unit n
      where n = ord c
            m = n - 0x10000
    unit u = BB.string7 "\\u" <> BB.word16HexFixed (fromIntegral u)

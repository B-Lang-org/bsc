-- A Tcl object that Haskell still holds when its session ends is released by
-- that session's thread, not by the thread of a later session.
-- Run against the compiled bsc package, through the launcher.
module Main (main) where

import Bluetcl (evalBluetcl, withBluetcl)
import HTcl (toTclObj)
import Control.Concurrent (threadDelay)
import Control.Monad (unless, void)
import Foreign.C.Types (CInt)
import Foreign.ForeignPtr.Unsafe (unsafeForeignPtrToPtr)
import Foreign.Ptr (Ptr, castPtr)
import Foreign.Storable (peek, poke)
import System.Mem (performMajorGC)

-- A Tcl_Obj starts with its reference count, in every Tcl version; these
-- are its low four bytes on the little-endian machines the build supports.
count :: Ptr CInt -> IO CInt
count = peek

require :: String -> Bool -> IO ()
require label ok = unless ok (ioError (userError label))

main :: IO ()
main = do
    ptrs <- withBluetcl $ \interp -> do
        void (evalBluetcl interp "expr 1")
        objs <- mapM (\n -> toTclObj ("late-release-" ++ show (n :: Int))) [1 .. 5]
        let ps = map (castPtr . unsafeForeignPtrToPtr) objs :: [Ptr CInt]
        -- a second reference of this probe's own keeps each object's memory
        -- valid after Haskell's reference is released
        mapM_ (\p -> count p >>= poke p . (+ 1)) ps
        held <- mapM count ps
        require ("unexpected reference counts in the session: " ++ show held) (all (== 2) held)
        pure ps
    -- no collection has run on these objects' wrappers yet
    left <- mapM count ptrs
    require ("the session's thread left Haskell's references behind: " ++ show left)
        (all (== 1) left)
    -- their finalizers run now, and a later session must not release again
    performMajorGC >> threadDelay 200000 >> performMajorGC >> threadDelay 200000
    withBluetcl $ \interp -> void (evalBluetcl interp "expr 1")
    after <- mapM count ptrs
    require ("a later session released the references again: " ++ show after)
        (all (== 1) after)
    putStrLn "withBluetcl: late release checks passed"

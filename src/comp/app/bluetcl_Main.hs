{-# LANGUAGE ForeignFunctionInterface #-}

-- Launcher for bluetcl. The Haskell RTS is started by the normal hs-main, then
-- we hand control to Tcl via a small C shim (bluetcl_shim.c) that runs Tcl_Main
-- and registers the Bluespec commands exported from Bluetcl. (Earlier, a C main
-- built with -no-hs-main started the RTS through htcl_initHaskellRTS; a Haskell
-- main lets bluetcl build like every other executable.)
module Main (main) where

import Bluetcl () -- force the blueshell_Init_Foreign export to be linked in
import TopUtils (getBluespecDir)
import Data.Functor (void)

-- The shim takes the program's arguments from the RTS, so none are passed.
foreign import ccall "run_bluetcl"
  c_run_bluetcl :: IO ()

main :: IO ()
main = do
  -- The Tcl side reads $BLUESPECDIR, so call getBluespecDir for its setenv side
  -- effect.
  void getBluespecDir
  c_run_bluetcl

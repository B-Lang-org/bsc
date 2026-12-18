module Classic (SyntaxMode(..),
                setSyntax, isSyntaxFrozen,
                isBSV, isClassic,
               ) where

import IOMutVar(MutableVar, newVar, readVar, writeVar)
import System.IO.Unsafe(unsafePerformIO)

data SyntaxMode = BSV | CLASSIC
                   deriving Eq

{-# NOINLINE syntax #-}
syntax :: MutableVar SyntaxMode
syntax = unsafePerformIO $ (newVar CLASSIC)

{-# NOINLINE syntaxFrozen #-}
syntaxFrozen :: MutableVar Bool
syntaxFrozen = unsafePerformIO $ newVar False

isSyntaxFrozen :: IO Bool
isSyntaxFrozen = readVar syntaxFrozen

setSyntax :: SyntaxMode -> IO ()
setSyntax m = writeVar syntax m

readSyntax :: IO SyntaxMode
readSyntax = do
  writeVar syntaxFrozen True
  readVar syntax

{-# NOINLINE isBSV #-}
isBSV :: () -> Bool
isBSV() = (unsafePerformIO readSyntax) == BSV

{-# NOINLINE isClassic #-}
isClassic :: () -> Bool
isClassic() = (unsafePerformIO readSyntax) == CLASSIC

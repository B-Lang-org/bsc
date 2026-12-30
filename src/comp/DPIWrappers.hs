module DPIWrappers ( genDPIWrappers ) where

import Verilog(VDPI(..), VDPIType(..), getVIdString)
import CCSyntax
import Error(ErrorHandle)
import Flags(Flags(..), quiet)
import FileNameUtil(mkDPICName, getRelativeFilePath, dropSuf)
import FileIOUtil(writeFileCatch)
import PPrint(ppReadable)
import TopUtils(putStrLnF, commentC)

import Control.Exception(evaluate)
import Control.Monad(unless)

-- ---------------------------------------------------------------------------
-- DPI wrappers for polymorphic foreign functions
--
-- A monomorphic foreign function needs no wrapper: its DPI-C import names the
-- user's C function directly (mkDPIDeclarations emits no c_identifier alias).
--
-- A polymorphic function is monomorphized into one fixed-width DPI import per
-- concrete width used (see ForeignFunctions.getDPIInstantiations).  Each such
-- import has a mangled SystemVerilog name and links, via a "c_identifier ="
-- alias, to a generated wrapper.  A fixed-width packed operand ("bit [W-1:0]")
-- is passed on the C side as a pointer to 32-bit words for every W (the
-- 'svBitVecVal *' of svdpi.h), which matches the polymorphic C function's
-- word-pointer ABI, so the wrapper just casts and forwards to the single real
-- C function:
--
--   void poly_add__w7_w7_w7_bs_dpi_wrapper(unsigned int *res,
--                                          unsigned int const *a,
--                                          unsigned int const *b,
--                                          unsigned int size) {
--     poly_add((unsigned int *)(res), (unsigned int *)(a),
--              (unsigned int *)(b), size);
--   }
--
-- Each wrapper is written to its own file, "dpi_wrapper_<import name>.c".  The
-- text of the file depends only on the import, so every module that uses the
-- import writes the same file, and the link step takes every file that it
-- finds for a function (see vGenFFuncs in bsc.hs).  The file includes no
-- header of a simulator, so the link step can compile it.
-- ---------------------------------------------------------------------------

-- Info for one wrapper: the SystemVerilog name of the import, the
-- c_identifier (the name of the wrapper), the C function, the return type
-- and the arguments (whether it is an input, and its type).
type WrapInfo = (String, String, String, VDPIType, [(Bool, VDPIType)])

-- An operand of the C function, as the wrapper supplies it.
data Operand = Param String Bool VDPIType  -- a parameter of the wrapper
             | Scratch String              -- storage that the wrapper declares

genDPIWrappers :: ErrorHandle ->
                  Flags -> String -> [String] -> [VDPI] ->
                  IO [CCFragment]
genDPIWrappers errh flags prefix blurb vdpis =
  do -- the imports that need a wrapper are those with a c_identifier alias
     -- and an underlying C function
     files <- mapM (writeWrapperFile errh flags prefix blurb)
                   [ (getVIdString name, wname, cfn, ret, map dirType args)
                   | VDPI name (Just wname) (Just cfn) ret args <- vdpis ]
     return $ concat files
  where dirType (_, isInput, t) = (isInput, t)

writeWrapperFile :: ErrorHandle -> Flags -> String -> [String] ->
                    WrapInfo -> IO [CCFragment]
writeWrapperFile errh flags prefix blurb (svname, wname, cfn, rett, args) =
  do let c_filename = mkDPICName (vdir flags) prefix svname
         c_filename_rel = getRelativeFilePath c_filename

         -- An operand of zero width is not an operand of the import (see
         -- ForeignFunctions.mkDPIDeclarations), but the C function still
         -- takes a word pointer for it, so the wrapper supplies zeroed
         -- storage.
         noResult = (rett == VDT_wide 0)
         c_ret = if noResult then VDT_void else rett
         mkOperand (i, (_, VDT_wide 0)) = Scratch (local ("a" ++ show i))
         mkOperand (i, (isInput, t))    = Param (local ("a" ++ show i)) isInput t
         operands = [ Scratch (local "res") | noResult ] ++
                    map mkOperand (zip [(0::Int)..] args)
         -- a name that the wrapper declares must not hide the C function
         local n = if n == cfn then n ++ "_" else n

         wrapper_type = mkWrapperType wname c_ret operands
         protos = [ mkRealDecl cfn c_ret operands, decl wrapper_type ]
         c_segments = [ comment "the C function and its wrapper have C linkage"
                                (cpp_ifdef "__cplusplus" [externC protos] protos)
                      , comment "the wrapper for one set of widths"
                                (define wrapper_type
                                        (mkWrapperBody cfn c_ret operands))
                      ]
         c_contents = commentC blurb ++ ppReadable (program c_segments)

     -- make the text first, so that a failure does not leave an empty file
     _ <- evaluate (length c_contents)
     writeFileCatch errh c_filename c_contents
     unless (quiet flags) $ putStrLnF $ "DPI wrapper file created: " ++
                                        (dropSuf c_filename_rel) ++ ".c"
     return c_segments

-- The prototype of the underlying (real) C function, whose ABI passes wide and
-- polymorphic values as 'unsigned int *' and scalars by value.
mkRealDecl :: String -> VDPIType -> [Operand] -> CCFragment
mkRealDecl cfn rett operands =
  decl $ function (retCType rett) (mkVar cfn)
                  [ decl $ (realOperandType o) (mkVar "") | o <- operands ]
  where realOperandType (Param _ _ t) = realCType t
        realOperandType (Scratch _)   = ptr . unsigned . int

mkWrapperType :: String -> VDPIType -> [Operand] -> CCFragment
mkWrapperType wname rett operands =
  let params = [ decl $ (dpiCType isInput t) (mkVar n)
               | Param n isInput t <- operands ]
      params' = if null params then [ decl $ void (mkVar "") ] else params
  in function (retCType rett) (mkVar wname) params'

mkWrapperBody :: String -> VDPIType -> [Operand] -> CCFragment
mkWrapperBody cfn rett operands =
  let call = (var cfn) `cCall` (map fwd operands)
      scratch = [ decl $ unsigned . int $ (mkVar n) `assign` (mkUInt32 0)
                | Scratch n <- operands ]
  in block (scratch ++
            [ if rett == VDT_void then stmt call else ret (Just call) ])

-- The C type of an operand as the simulator passes it to the wrapper (the
-- DPI ABI): a fixed-width packed operand is a pointer to 32-bit words, which
-- the wrapper may not write when the operand is an input; scalars are by
-- value.
dpiCType :: Bool -> VDPIType -> (CCFragment -> CCFragment)
dpiCType _     VDT_void       = void
dpiCType _     VDT_byte       = userType "unsigned char"
dpiCType _     VDT_int        = unsigned . int
dpiCType _     VDT_longint    = unsigned . long . long
dpiCType True  (VDT_wide _)   = ptr . constant . unsigned . int
dpiCType False (VDT_wide _)   = ptr . unsigned . int
dpiCType True  VDT_string     = ptr . constant . char
dpiCType False VDT_string     = ptr . char
dpiCType True  VDT_poly       = ptr . constant . unsigned . int
dpiCType False VDT_poly       = ptr . unsigned . int

-- The C type of an operand as seen by the real function.
realCType :: VDPIType -> (CCFragment -> CCFragment)
realCType VDT_void      = void
realCType VDT_byte      = userType "unsigned char"
realCType VDT_int       = unsigned . int
realCType VDT_longint   = unsigned . long . long
realCType (VDT_wide _)  = ptr . unsigned . int
realCType VDT_string    = ptr . char
realCType VDT_poly      = ptr . unsigned . int

-- The C type of the return value (scalars; wide/poly returns go via an output
-- argument, so the actual return is void in that case).
retCType :: VDPIType -> (CCFragment -> CCFragment)
retCType = realCType

-- Supply an operand to the real C function: a parameter is forwarded, with a
-- cast for a packed operand or a string (an input is const for the wrapper
-- only); storage of the wrapper is passed by address.
fwd :: Operand -> CCExpr
fwd (Scratch nm) = cAddr (var nm)
fwd (Param nm _ (VDT_wide _)) = cCast (ptrType (classType "unsigned int")) (var nm)
fwd (Param nm _ VDT_poly)     = cCast (ptrType (classType "unsigned int")) (var nm)
fwd (Param nm _ VDT_string)   = cCast (ptrType (classType "char")) (var nm)
fwd (Param nm _ _)            = var nm

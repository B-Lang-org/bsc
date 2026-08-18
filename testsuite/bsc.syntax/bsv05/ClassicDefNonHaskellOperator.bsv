package ClassicDefNonHaskellOperator;

// Classic text in a bluespec_classic_def attribute gets the same check as
// a Classic file: an operator with a character that GHC's lexer rejects
// is an error (P0227), which -demote-errors turns into a warning.
// The same character in a string literal is not reported.

(* bluespec_classic_def = "(»») :: Bit 8 -> Bit 8 -> Bit 8; (»») x y = x" *)
function String quoted();
   return "«quoted»";
endfunction

endpackage

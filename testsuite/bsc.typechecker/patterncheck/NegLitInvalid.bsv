// UInt takes no negative unsized literal.  The pattern is accepted by the
// parser and the typechecker, and is an error when the match is
// elaborated.
function Integer uintArm(UInt#(2) x);
   case (x) matches
      -1: return 0;
      default: return 1;
   endcase
endfunction

(* synthesize *)
module sysNegLitInvalid(Empty);
   messageM("uintArm(3) = " + integerToString(uintArm(3)));
endmodule

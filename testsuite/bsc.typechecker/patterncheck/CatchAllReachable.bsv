// A catch-all arm after every constructor of a type with several is
// reachable: a constructor pattern is a tag test, which fails for an unused
// tag encoding and for an undefined value.  No arm here is redundant, and
// elaboration reaches both catch-all arms.
typedef union tagged {
   void Red;
   Bit#(8) Green;
   Bool Blue;
} Color deriving (Bits, Eq);

function Integer colorArm(Color c);
   case (c) matches
      tagged Red: return 0;
      tagged Green .g: return 1;
      tagged Blue .b: return 2;
      default: return 3;
   endcase
endfunction

function Integer maybeArm(Maybe#(Bit#(8)) m);
   case (m) matches
      tagged Invalid: return 0;
      tagged Valid .x: return 1;
      default: return 2;
   endcase
endfunction

// The fourth arm matches when the first component is undefined.
function Integer pairArm(Tuple2#(Bool, Bool) v);
   case (v) matches
      { True, True }: return 0;
      { True, False }: return 1;
      { False, .* }: return 2;
      { .*, True }: return 3;
      default: return 4;
   endcase
endfunction

(* synthesize *)
module sysCatchAllReachable(Empty);
   Color spare = unpack(10'b11_0000_0000);
   Maybe#(Bit#(8)) undef = ?;
   Bool undefBool = ?;
   messageM("colorArm(spare tag) = " + integerToString(colorArm(spare)));
   messageM("maybeArm(?) = " + integerToString(maybeArm(undef)));
   messageM("pairArm(?, True) = " + integerToString(pairArm(tuple2(undefBool, True))));
   messageM("pairArm(?, False) = " + integerToString(pairArm(tuple2(undefBool, False))));
endmodule

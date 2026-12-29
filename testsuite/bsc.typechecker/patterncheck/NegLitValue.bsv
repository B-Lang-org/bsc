// Which arm a value takes when the arms are negative literal patterns.
// The arm is read at elaboration, so a pattern that lost its minus sign,
// or took a different value from the one the checker assumes, shows here.

// Bit#(2): -1 is 3 and -2 is 2
function Integer bitArm(Bit#(2) x);
   case (x) matches
      -1: return 0;
      -2: return 1;
      1: return 2;
      0: return 3;
   endcase
endfunction

// Int#(2): -2 is the least value
function Integer intArm(Int#(2) x);
   case (x) matches
      -2: return 0;
      -1: return 1;
      0: return 2;
      1: return 3;
   endcase
endfunction

// UInt#(2) takes a negative literal only when it is sized: -2'd1 is 3
function Integer uintArm(UInt#(2) x);
   case (x) matches
      -2'd1: return 0;
      -2'd2: return 1;
      2'd1: return 2;
      2'd0: return 3;
   endcase
endfunction

function Integer integerArm(Integer x);
   case (x) matches
      -7: return 0;
      7: return 1;
      default: return 2;
   endcase
endfunction

// inside a tagged union and a tuple
function Integer nestedArm(Maybe#(Tuple2#(Int#(2), Bool)) x);
   case (x) matches
      tagged Valid { -1, True }: return 0;
      tagged Valid { -1, .* }: return 1;
      tagged Valid .*: return 2;
      tagged Invalid: return 3;
   endcase
endfunction

// with a guard
function Integer guardArm(Int#(2) x, Bool b);
   case (x) matches
      -1 &&& b: return 0;
      -1: return 1;
      default: return 2;
   endcase
endfunction

// -0 is 0, also at width 0
function Integer zeroArm(Int#(0) x);
   case (x) matches
      -0: return 0;
   endcase
endfunction

function Integer zeroBitArm(Bit#(0) x);
   case (x) matches
      -0: return 0;
   endcase
endfunction

(* synthesize *)
module sysNegLitValue(Empty);
   Int#(2) least = minBound;
   messageM("bitArm(3, 2, 1, 0) = " + integerToString(bitArm(3))
            + integerToString(bitArm(2)) + integerToString(bitArm(1))
            + integerToString(bitArm(0)));
   messageM("intArm(least, -1, 0, 1) = " + integerToString(intArm(least))
            + integerToString(intArm(-1)) + integerToString(intArm(0))
            + integerToString(intArm(1)));
   messageM("uintArm(3, 2, 1, 0) = " + integerToString(uintArm(3))
            + integerToString(uintArm(2)) + integerToString(uintArm(1))
            + integerToString(uintArm(0)));
   messageM("integerArm(-7, 7, 0) = " + integerToString(integerArm(-7))
            + integerToString(integerArm(7)) + integerToString(integerArm(0)));
   messageM("nestedArm = "
            + integerToString(nestedArm(tagged Valid tuple2(-1, True)))
            + integerToString(nestedArm(tagged Valid tuple2(-1, False)))
            + integerToString(nestedArm(tagged Valid tuple2(1, True)))
            + integerToString(nestedArm(tagged Invalid)));
   messageM("guardArm = " + integerToString(guardArm(-1, True))
            + integerToString(guardArm(-1, False))
            + integerToString(guardArm(1, True)));
   messageM("zeroArm(0) = " + integerToString(zeroArm(0)));
   messageM("zeroBitArm(0) = " + integerToString(zeroBitArm(0)));
endmodule

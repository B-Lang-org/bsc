// Which arm a value takes when the arms are real literal patterns, in each
// place a pattern can stand.  The arm is read at elaboration.

// the pattern -0.0 matches both zeros, as the pattern 0.0 does
function Integer negZeroArm(Real x);
   case (x) matches
      -0.0: return 0;
      default: return 1;
   endcase
endfunction

// literals with an exponent and with underscores
function Integer spellingArm(Real x);
   case (x) matches
      1.5e1: return 0;
      5e-1: return 1;
      1_0.2_5: return 2;
      -2.5E-1: return 3;
      default: return 4;
   endcase
endfunction

typedef struct {
   Real re;
   Bool flag;
} Pair;

// inside a tagged union, a tuple and a struct
function Integer nestedArm(Maybe#(Tuple2#(Real, Pair)) x);
   case (x) matches
      tagged Valid { -1.5, Pair { re: 2.5, flag: True } }: return 0;
      tagged Valid { -1.5, Pair { re: -2.5 } }: return 1;
      tagged Valid { 1.5, .* }: return 2;
      tagged Valid .*: return 3;
      tagged Invalid: return 4;
   endcase
endfunction

// in a condition with "matches", with a filter, and in the conditional
// operator
function Integer condArm(Real x, Bool b);
   if (x matches -1.5 &&& b)
      return 0;
   else if (x matches 1.5)
      return 1;
   else
      return (x matches 2.5 ? 2 : 3);
endfunction

// A type with RealLiteral and Eq instances and no Arith instance.  The
// minus sign is part of the literal that fromReal converts, so the pattern
// -1.5 needs no negate, and it is the negative value that matches.
typedef struct {
   Bool neg;
} Sign deriving (Eq);

instance RealLiteral#(Sign);
   function Sign fromReal(Real x) = Sign { neg: x < 0 };
endinstance

function Integer signArm(Sign s);
   case (s) matches
      -1.5: return 0;
      default: return 1;
   endcase
endfunction

// The comparison is exact: the sum 0.1 + 0.2 differs from the literal 0.3
// by a rounding error and does not match the pattern 0.3.
function Integer roundingArm(Real x);
   case (x) matches
      0.3: return 0;
      default: return 1;
   endcase
endfunction

(* synthesize *)
module sysPatternRealForms(Empty);
   Pair t1 = Pair { re: 2.5, flag: True };
   Pair t2 = Pair { re: -2.5, flag: True };
   Pair t3 = Pair { re: 2.5, flag: False };
   messageM("negZeroArm(0.0, -0.0, 1.0) = " + integerToString(negZeroArm(0.0))
            + integerToString(negZeroArm(-0.0))
            + integerToString(negZeroArm(1.0)));
   messageM("spellingArm(15.0, 0.5, 10.25, -0.25, 0.25) = "
            + integerToString(spellingArm(15.0))
            + integerToString(spellingArm(0.5))
            + integerToString(spellingArm(10.25))
            + integerToString(spellingArm(-0.25))
            + integerToString(spellingArm(0.25)));
   messageM("nestedArm = "
            + integerToString(nestedArm(tagged Valid tuple2(-1.5, t1)))
            + integerToString(nestedArm(tagged Valid tuple2(-1.5, t2)))
            + integerToString(nestedArm(tagged Valid tuple2(1.5, t1)))
            + integerToString(nestedArm(tagged Valid tuple2(-1.5, t3)))
            + integerToString(nestedArm(tagged Invalid)));
   messageM("condArm = " + integerToString(condArm(-1.5, True))
            + integerToString(condArm(1.5, True))
            + integerToString(condArm(2.5, True))
            + integerToString(condArm(-1.5, False)));
   messageM("signArm(negative, positive) = "
            + integerToString(signArm(Sign { neg: True }))
            + integerToString(signArm(Sign { neg: False })));
   messageM("roundingArm(0.3, 0.1 + 0.2) = "
            + integerToString(roundingArm(0.3))
            + integerToString(roundingArm(0.1 + 0.2)));
endmodule

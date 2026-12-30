function Bool incompleteReal(Real x);
   return (case (x) matches
              0.0: False;
              1.0: True;
           endcase);
endfunction

// Numeric equality identifies positive and negative zero.
function Bool redundantSignedZero(Real x);
   return (case (x) matches
              0.0: False;
              -0.0: True;
              default: True;
           endcase);
endfunction

// Prelude's Literal Real conversion is closed and canonicalizes 1 to 1.0.
function Bool redundantIntegerReal(Real x);
   return (case (x) matches
              1: False;
              1.0: True;
              default: True;
           endcase);
endfunction

function Bool completeReal(Real x);
   return (case (x) matches
              0.0: False;
              default: True;
           endcase);
endfunction

typedef struct {
   Bit#(1) value;
} TinyReal deriving (Bits, Eq);

instance RealLiteral#(TinyReal);
   function TinyReal fromReal(Real x);
      return TinyReal { value: 0 };
   endfunction
endinstance

// A custom conversion is arbitrary and therefore deliberately opaque.
function Bool opaqueCustomReal(TinyReal x);
   return (case (x) matches
              1.0: False;
              2.0: True;
           endcase);
endfunction

// The minus sign is part of the literal: 1.5 and -1.5 are two values, and
// -15e-1 is -1.5 again.
function Bool signedReal(Real x);
   return (case (x) matches
              1.5: False;
              -1.5: True;
              -15e-1: False;
              default: True;
           endcase);
endfunction

// A negative literal in an example with two columns.
function Bool signedRealPair(Tuple2#(Real, Bool) p);
   return (case (p) matches
              { 1.5, .* }: False;
              { -1.5, True }: True;
           endcase);
endfunction

// The integer pattern -1 is -1.0, and the integer pattern 0 is -0.0.
function Bool negativeIntegerReal(Real x);
   return (case (x) matches
              -1: False;
              -1.0: True;
              0: False;
              -0.0: True;
              default: True;
           endcase);
endfunction

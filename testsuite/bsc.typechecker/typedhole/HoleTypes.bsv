package HoleTypes;

// Typed holes of a module, action, function, struct, zero-width and
// Bool type.

typedef struct { Bit#(8) a; Bool b; } S deriving (Bits);

function Bit#(8) apply(function Bit#(8) fn(Bit#(4) x));
   return fn(3);
endfunction

module mkHoleTypes(Empty);
   Reg#(Bit#(8)) r1 <- mkReg(0);
   Reg#(S) r2 <- mkRegU;
   Reg#(Bit#(0)) r3 <- mkRegU;
   Reg#(Bit#(8)) r4 <- __;

   rule ra;
      Action a = __;
      a;
   endrule

   rule rb;
      r1 <= apply(__);
   endrule

   rule rc;
      r2 <= __;
   endrule

   rule rd;
      r3 <= __;
   endrule

   rule re (__);
      r1 <= 1;
   endrule
endmodule

endpackage

package HoleRepeated;

// The target of an assignment is typechecked for its read and for its
// write: a typed hole in it is reported once.

typedef struct { Bit#(8) a; Bit#(8) b; } Pair deriving (Bits);

module mkHoleRepeated(Empty);
   Reg#(Pair) regs[4];
   for (Integer i = 0; i < 4; i = i + 1)
      regs[i] <- mkRegU;

   Reg#(Bit#(8)) arr[4];
   arr[__] <- mkRegU;

   rule r;
      regs[__].a <= 1;
   endrule
endmodule

endpackage

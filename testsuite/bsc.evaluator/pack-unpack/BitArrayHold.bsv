package BitArrayHold;

// Bit-array update (w[0] = 1) looks through a held pack to its applied
// concatenation instead of falling back to bitwise mask-and-OR.
typedef struct { Bit#(4) hi; Bit#(4) lo; } Pair deriving (Bits);

(* synthesize *)
module mkBitArrayHold(Empty);
   Reg#(Bit#(4)) r <- mkRegU;
   Reg#(Bit#(4)) a <- mkRegU;
   Reg#(Bit#(8)) out <- mkRegU;
   rule go;
      Pair s = Pair { hi: r, lo: a };
      Bit#(8) w = pack(s);
      w[0] = 1;
      out <= w;
   endrule
endmodule

endpackage

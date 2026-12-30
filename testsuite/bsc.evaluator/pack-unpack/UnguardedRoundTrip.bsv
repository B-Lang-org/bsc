package UnguardedRoundTrip;
import Vector::*;

typedef struct { Bit#(8) raw; } Box;

instance Bits#(Box, 8);
   function Bit#(8) pack(Box b) = message("ENTERED-PACK", b.raw);
   function Box unpack(Bit#(8) v) = message("ENTERED-UNPACK", Box { raw: v });
endinstance

// An unguarded vector of custom structs has no implicit conditions, so
// unpack(pack(v)) holds and cancels without elaborating the instance
// methods, and selecting element 1 wires rs_1 straight to dst.
(* synthesize *)
module mkUnguardedRoundTrip(Empty);
   Vector#(3, Reg#(Box)) rs <- replicateM(mkRegU);
   Reg#(Box) dst <- mkRegU;

   rule use_middle;
      Vector#(3, Box) v = readVReg(rs);
      Vector#(3, Box) w = unpack(pack(v));
      dst <= w[1];
   endrule
endmodule
endpackage

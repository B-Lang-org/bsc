import Vector::*;

// A rule with 4000 register writes, whose values are 4000 definitions.
// The inline pass reads the references of the whole rule body.

(* synthesize *)
module sysWideRule();
   Reg#(Bit#(32)) src <- mkRegU;
   Vector#(4000, Reg#(Bit#(32))) dst <- replicateM(mkRegU);

   rule writeAll;
      for (Integer i = 0; i < 4000; i = i + 1)
         dst[i] <= src + fromInteger(i + 1);
   endrule
endmodule

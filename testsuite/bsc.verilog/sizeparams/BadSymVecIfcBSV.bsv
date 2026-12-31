import Vector::*;

(* synthesize *)
module mkBadSymVecIfc (Vector#(n, Reg#(Bit#(8))));
   Vector#(n, Reg#(Bit#(8))) rs <- replicateM(mkReg(0));
   return rs;
endmodule

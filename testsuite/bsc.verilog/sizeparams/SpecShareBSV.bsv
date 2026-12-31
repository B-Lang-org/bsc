// Two instances with the same size and different ordinary parameters share
// one specialization and keep separate state.
interface ShareIfc#(numeric type w);
   method Bit#(w) get;
endinterface

(* synthesize *)
module mkShare#(parameter Bit#(w) start)(ShareIfc#(w));
   Reg#(Bit#(w)) r <- mkReg(start);
   rule inc;
      r <= r + 1;
   endrule
   method get = r;
endmodule

(* synthesize *)
module sysSpecShareBSV(Empty);
   ShareIfc#(8) a <- mkShare(3);
   ShareIfc#(8) b <- mkShare(100);
   ShareIfc#(12) c <- mkShare(7);
   Reg#(Bit#(2)) n <- mkReg(0);
   rule show;
      $display("%d %d %d", a.get, b.get, c.get);
      n <= n + 1;
      if (n == 2) $finish(0);
   endrule
endmodule

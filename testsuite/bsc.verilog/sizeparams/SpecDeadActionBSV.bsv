// An action and a mux arm under a condition that the size decides.  The slice
// is in range only at the sizes where the condition holds.
interface DeadActionIfc#(numeric type w);
   method Action act(Bit#(w) x);
   method Bit#(8) count;
   method Bit#(8) low;
   method Bit#(8) pick(Bit#(w) x);
endinterface

(* synthesize *)
module mkDeadAction(DeadActionIfc#(w));
   Reg#(Bit#(8)) r <- mkReg(0);
   Reg#(Bit#(8)) r2 <- mkReg(8'h11);
   Bit#(8) k = fromInteger(valueOf(w));
   method Action act(x);
      r <= r + 1;
      if (k >= 8)
         r2 <= x[7:0];
   endmethod
   method count = r;
   method low = r2;
   method pick(x) = (k >= 8) ? x[7:0] : 8'h5A;
endmodule

(* synthesize *)
module sysSpecDeadActionBSV(Empty);
   DeadActionIfc#(4)  a <- mkDeadAction;
   DeadActionIfc#(12) b <- mkDeadAction;
   Reg#(Bit#(4)) n <- mkReg(0);
   rule drive;
      a.act(4'h9);
      b.act(12'hABC);
   endrule
   rule show;
      $display("%d count %h %h low %h %h pick %h %h", n, a.count, b.count, a.low, b.low,
               a.pick(4'h9), b.pick(12'hABC));
      n <= n + 1;
      if (n == 3) $finish(0);
   endrule
endmodule

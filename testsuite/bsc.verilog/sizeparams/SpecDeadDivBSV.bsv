// An action and a mux arm under a condition that the size decides.  Their
// divisor is zero at the size where the condition does not hold.
interface DeadDivIfc#(numeric type w);
   method Action act(Bit#(w) x);
   method Bit#(8) count;
   method Bit#(w) quot;
   method Bit#(w) pick(Bit#(w) x);
endinterface

(* synthesize *)
module mkDeadDiv(DeadDivIfc#(w));
   Reg#(Bit#(8)) r <- mkReg(0);
   Reg#(Bit#(w)) r2 <- mkReg(1);
   Bit#(w) k = fromInteger(valueOf(w));
   method Action act(x);
      r <= r + 1;
      if (k != 4)
         r2 <= x / (k - 4);
   endmethod
   method count = r;
   method quot = r2;
   method pick(x) = (k != 4) ? (x % (k - 4)) : 5;
endmodule

(* synthesize *)
module sysSpecDeadDivBSV(Empty);
   DeadDivIfc#(4)  a <- mkDeadDiv;
   DeadDivIfc#(12) b <- mkDeadDiv;
   Reg#(Bit#(4)) n <- mkReg(0);
   rule drive;
      a.act(4'h9);
      b.act(12'hABC);
   endrule
   rule show;
      $display("%d count %h %h quot %h %h pick %h %h", n, a.count, b.count, a.quot, b.quot,
               a.pick(4'h9), b.pick(12'hABC));
      n <= n + 1;
      if (n == 3) $finish(0);
   endrule
endmodule

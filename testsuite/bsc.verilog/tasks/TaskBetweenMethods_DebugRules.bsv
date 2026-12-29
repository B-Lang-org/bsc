// $time as an argument of $display is a value-returning task whose result
// cannot get out of its rule.  The two debug rules of the sub-module must
// not order getX before setY: both rules of the caller fire in every cycle.

interface SubIfc;
   method Bit#(8) getX();
   method Action setY(Bit#(8) v);
endinterface

(* synthesize *)
module mkTaskBetweenMethods_DebugRules_Sub (SubIfc);
   Reg#(Bit#(8)) x <- mkReg(0);
   Reg#(Bit#(8)) y <- mkReg(0);
   Reg#(Bit#(8)) n <- mkReg(0);

   // (the tasks execute in the middle of the cycle in Verilog and at its
   // end in Bluesim; the rules stop printing before the end of the
   // simulation, where the two simulators differ)
   rule r_a;
      let t <- $time;
      if (x < 4) $display("cycle %0d: x=%0d", (t + 5) / 10, x);
      x <= x + 1;
   endrule

   rule r_b;
      let t <- $time;
      if (n < 4) $display("cycle %0d: y=%0d", (t + 5) / 10, y);
      n <= n + 1;
   endrule

   method Bit#(8) getX() = x;

   method Action setY(Bit#(8) v);
      y <= v;
   endmethod
endmodule

(* synthesize *)
module sysTaskBetweenMethods_DebugRules ();
   SubIfc sub <- mkTaskBetweenMethods_DebugRules_Sub;
   Reg#(Bit#(4)) cyc  <- mkReg(0);
   Reg#(Bit#(8)) nset <- mkReg(0);
   Reg#(Bit#(8)) nget <- mkReg(0);
   Wire#(Bit#(8)) wv  <- mkDWire(0);

   rule r_set (cyc < 3);
      sub.setY(nset);
      nset <= nset + 1;
      wv <= nset + 1;
   endrule

   rule r_get (cyc < 3);
      nget <= nget + sub.getX + wv;
   endrule

   rule tick;
      cyc <= cyc + 1;
      if (cyc == 6) begin
         $display("nset=%0d nget=%0d", nset, nget);
         $finish(0);
      end
   endrule
endmodule

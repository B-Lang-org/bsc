interface CountIfc;
   method Bit#(8) val();
   method Bit#(8) r2_count();
endinterface

// As in PreemptedValueMethod, the more urgent rule r conflicts with val, so
// RDY_val is !WILL_FIRE_RL_r: val is not ready in the cycles where x is odd.
// val is more urgent than r2, which conflicts with val (val reads y before r2
// writes it, and v after r2 sets it) but not with r, so r2 can fire exactly
// in the cycles where val is not ready.
(* synthesize *)
module mkPreemptedValueMethodWillFire(CountIfc);
   Reg#(Bit#(8)) x <- mkReg(0);
   RWire#(Bit#(8)) w <- mkRWire;
   Reg#(Bit#(8)) y <- mkReg(0);
   RWire#(Bit#(8)) v <- mkRWire;

   (* descending_urgency = "r, val, r2" *)
   rule r (x[0] == 1);
      w.wset(x);
      x <= x + 1;
   endrule

   rule s (x[0] == 0);
      x <= x + 1;
   endrule

   rule r2;
      v.wset(y);
      y <= y + 1;
   endrule

   method Bit#(8) val() = (isValid(w.wget) ? x : 0) + (isValid(v.wget) ? y : 0);
   method Bit#(8) r2_count() = y;
endmodule

// r2 fires in the odd cycles, so r2_count rises every other cycle.
(* synthesize *)
module sysPreemptedValueMethodWillFire();
   CountIfc dut <- mkPreemptedValueMethodWillFire;
   Reg#(UInt#(4)) cycle <- mkReg(0);

   rule count;
      cycle <= cycle + 1;
   endrule

   rule show (cycle < 8);
      $display("cycle %0d: r2 count = %0d", cycle, dut.r2_count);
   endrule

   rule done (cycle == 8);
      $finish(0);
   endrule
endmodule

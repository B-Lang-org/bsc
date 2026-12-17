interface ValueIfc;
   method Bit#(8) val();
endinterface

// val has no condition of its own, but the more urgent rule r conflicts
// with it (val reads x before r writes it, and w after r sets it), so
// RDY_val is !WILL_FIRE_RL_r.  r fires in the cycles where x is odd.
(* synthesize *)
module mkPreemptedValueMethod(ValueIfc);
   Reg#(Bit#(8)) x <- mkReg(0);
   RWire#(Bit#(8)) w <- mkRWire;

   (* descending_urgency = "r, val" *)
   rule r (x[0] == 1);
      w.wset(x);
      x <= x + 1;
   endrule

   rule s (x[0] == 0);
      x <= x + 1;
   endrule

   // In a cycle where r fires, the hardware value is x + 100, but executing
   // val before r gives x and r before val gives x + 101.
   method Bit#(8) val() = x + (isValid(w.wget) ? 100 : 0);
endmodule

// show must wait for RDY_val, so it prints only even cycles, where val = x.
(* synthesize *)
module sysPreemptedValueMethod();
   ValueIfc dut <- mkPreemptedValueMethod;
   Reg#(UInt#(4)) cycle <- mkReg(0);

   rule count;
      cycle <= cycle + 1;
   endrule

   rule show (cycle < 8);
      $display("cycle %0d: val = %0d", cycle, dut.val);
   endrule

   rule done (cycle == 8);
      $finish(0);
   endrule
endmodule

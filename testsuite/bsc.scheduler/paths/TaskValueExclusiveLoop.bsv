// A loop through the value of a task is an error (G0032) also when the
// rules on the loop can never fire in the same cycle.  The check runs before
// scheduling, so it does not know that r1 and r2 exclude each other.  The
// same loop with a pure expression in place of the task (s = w1 + 7) is
// rejected in the same way.

(* synthesize *)
module sysTaskValueExclusiveLoop ();
   Wire#(Bit#(32)) w1 <- mkDWire(3);
   Wire#(Bit#(32)) w2 <- mkDWire(5);
   Reg#(Bit#(32)) acc <- mkReg(0);
   Reg#(Bool) phase <- mkReg(False);

   rule r1 (!phase);
      Bit#(32) s <- $swriteAV("%0d", w1);
      w2 <= s;
   endrule

   rule r2 (phase);
      w1 <= w2 + 1;
      acc <= w2;
   endrule

   rule flip;
      phase <= !phase;
   endrule
endmodule

// The only call of a polymorphic function is in a rule that can never
// fire, so the generated Verilog has no call and no import of it.

import "BDPI" function ActionValue#(Bit#(n)) poly_action(Bit#(n) x, Bit#(32) n);

(* synthesize *)
module sysDPIPolyNoCall ();
   Reg#(Bit#(12)) c <- mkReg(0);

   (* descending_urgency = "count, never" *)
   rule count;
      c <= c + 1;
      $display("%0d", c);
      if (c == 2) $finish(0);
   endrule

   // conflicts with the more urgent rule, which always fires
   rule never;
      Bit#(12) v <- poly_action(c, 12);
      c <= v;
   endrule
endmodule

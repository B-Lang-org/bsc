import ProbeWire::*;

// The id method of mkProbeWire conflicts with itself, so every use goes
// to one port.  The two rules that use it here are never enabled in the
// same cycle, so the port can be shared, and the Verilog and Bluesim
// outputs agree.

(* synthesize *)
module sysResourceSelfConflictOK (Empty);
   ProbeWire#(Bit#(8)) pw <- mkProbeWire;
   Reg#(Bit#(8)) n <- mkReg(0);

   rule even (n[0] == 0);
      $display("even %d", pw.id(n + 10));
   endrule

   rule odd (n[0] == 1);
      $display("odd  %d", pw.id(n + 20));
   endrule

   rule step;
      n <= n + 1;
      if (n == 3) $finish(0);
   endrule
endmodule

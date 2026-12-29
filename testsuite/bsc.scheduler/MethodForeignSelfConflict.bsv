// An Action or ActionValue method that calls a foreign function or system
// task (such as $display) cannot be CF or SBR with itself: a synthesized
// module has only one enable wire for the method, so two callers firing in
// the same cycle drop one of the calls in Verilog (while Bluesim runs both).
// Distinct methods calling $display (log vs ping) remain CF and can still
// fire in the same cycle.

interface Logger;
   method Action log(Bit#(8) x);
   method Action ping();
endinterface

(* synthesize *)
module mkForeignSelfSub(Logger);
   Reg#(Bit#(8)) r <- mkReg(0);

   method Action log(Bit#(8) x);
      r <= x;
      $display("log %0d", x);
   endmethod

   method Action ping();
      $display("ping");
   endmethod
endmodule

// The urgency of the callers is given, so that the cycle in which each
// caller fires does not depend on a choice of the compiler.
(* synthesize *)
(* descending_urgency = "rLog1, rLog2", descending_urgency = "rPing1, rPing2" *)
module sysMethodForeignSelfConflict(Empty);
   Logger l <- mkForeignSelfSub;
   Reg#(Bool) dLog1 <- mkReg(False);
   Reg#(Bool) dLog2 <- mkReg(False);
   Reg#(Bool) dPing1 <- mkReg(False);
   Reg#(Bool) dPing2 <- mkReg(False);
   Reg#(UInt#(4)) cLog1 <- mkReg(0);
   Reg#(UInt#(4)) cLog2 <- mkReg(0);
   Reg#(UInt#(4)) cPing1 <- mkReg(0);
   Reg#(UInt#(4)) cPing2 <- mkReg(0);
   Reg#(UInt#(4)) cyc <- mkReg(0);

   rule rLog1 ((cyc == 1 || cyc == 2) && !dLog1);
      l.log(1);
      cLog1 <= cyc;
      dLog1 <= True;
   endrule

   rule rLog2 ((cyc == 1 || cyc == 2) && !dLog2);
      l.log(2);
      cLog2 <= cyc;
      dLog2 <= True;
   endrule

   rule rPing1 ((cyc == 1 || cyc == 2) && !dPing1);
      l.ping();
      cPing1 <= cyc;
      dPing1 <= True;
   endrule

   rule rPing2 ((cyc == 1 || cyc == 2) && !dPing2);
      l.ping();
      cPing2 <= cyc;
      dPing2 <= True;
   endrule

   rule step;
      cyc <= cyc + 1;
      if (cyc == 4) begin
         $display("cycles: log=%0d,%0d ping=%0d,%0d", cLog1, cLog2, cPing1, cPing2);
         $finish(0);
      end
   endrule
endmodule

// The same callers without an urgency attribute: the compiler chooses
// which caller of each pair goes first, and warns about the choice.
(* synthesize *)
module mkMethodForeignSelfConflictArb(Empty);
   Logger l <- mkForeignSelfSub;
   Reg#(Bool) a <- mkReg(False);
   Reg#(Bool) b <- mkReg(False);

   rule rLog1 (a);
      l.log(1);
   endrule

   rule rLog2 (b);
      l.log(2);
   endrule

   rule rPing1 (a);
      l.ping();
   endrule

   rule rPing2 (b);
      l.ping();
   endrule
endmodule

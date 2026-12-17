import RegFile::*;
import Vector::*;

// The rule go only runs acts[x] when x is 0, so only acts[0] can run.
// bsc keeps the other three writes with a False condition, and their reads
// of the register file get no port from the scheduler.
(* synthesize *)
module sysDeadMultiPortRead(Empty);
   RegFile#(Bit#(2), Bit#(8)) rf <- mkRegFileFull;
   Reg#(Bit#(2)) x <- mkReg(0);
   Vector#(4, Reg#(Bit#(8))) os <- replicateM(mkReg(0));
   Reg#(Bit#(3)) idx <- mkReg(0);
   Reg#(Bit#(4)) cyc <- mkReg(0);

   function Action act(Integer n);
      action
         os[n] <= rf.sub(fromInteger(n));
      endaction
   endfunction
   Vector#(4, Action) acts = genWith(act);

   rule init (idx < 4);
      rf.upd(truncate(idx), zeroExtend(idx) + 8'h10);
      idx <= idx + 1;
   endrule

   rule go (idx == 4);
      if (x == 0) acts[x];
   endrule

   rule show;
      $display("%0d: %h %h %h %h", cyc, os[0], os[1], os[2], os[3]);
      cyc <= cyc + 1;
      if (cyc == 6) $finish(0);
   endrule
endmodule

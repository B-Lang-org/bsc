// G0006: the more urgent rule r conflicts with the part of the split method
// a that writes c, so a cannot execute in a cycle where sel is set and r
// fires.  The part that writes d is never blocked.

interface Ifc;
   method Action a;
   method Bit#(8) cur;
endinterface

(* synthesize, always_ready *)
module sysAlwaysReadySplitBlocked(Ifc);
   Reg#(Bool) sel <- mkReg(False);
   Reg#(Bit#(8)) c <- mkReg(0);
   Reg#(Bit#(8)) d <- mkReg(0);

   rule flip;
      sel <= !sel;
   endrule

   (* descending_urgency = "r, a" *)
   rule r (c[0] == 1);
      c <= c + 2;
   endrule

   method Action a;
      (* split *)
      if (sel) c <= c + 1; else d <= d + 1;
   endmethod

   method cur = c;
endmodule

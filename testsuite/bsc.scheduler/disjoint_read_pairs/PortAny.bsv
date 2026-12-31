// A method whose one port takes any number of uses (multiplicity 0).
// The three callers never fire together, so the port needs no priority
// among them.  With a priority, the calls of r1 and r2, one of which
// always fires, would hide the call of go, and the enable of go would
// be reported as unused.

interface SubIfc;
   method Action act();
endinterface

import "BVI" SubMod =
module mkSub (SubIfc);
   default_clock clk(CLK);
   default_reset rst(RST_N);
   method act[0]() enable(EN_ACT);
   schedule (act) CF (act);
endmodule

interface TopIfc;
   method Action go(Bool c);
endinterface

(* synthesize *)
module sysPortAny(TopIfc);
   SubIfc s <- mkSub;
   Reg#(Bit#(8)) a <- mkReg(0);
   Reg#(Bit#(8)) b <- mkReg(0);
   rule r1 (a[0] == 1); s.act; endrule
   rule r2 (a[0] == 0); s.act; endrule
   // never ready: (a & b) is at most a
   method Action go(Bool c) if ((a & b) > a); if (c) s.act; endmethod
endmodule

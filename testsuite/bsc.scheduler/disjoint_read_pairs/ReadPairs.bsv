// Rules whose disjointness the allocation of a method's port reads.

interface SubIfc;
   method Bit#(8) val(Bit#(8) x);
   method Action  actArg(Bit#(8) x);
   method Action  act();
   method Action  actSelf();
endinterface

// Each method has one port.  actSelf conflicts with itself.
import "BVI" SubMod =
module mkSub (SubIfc);
   default_clock clk(CLK);
   default_reset rst(RST_N);
   method RES val(XV);
   method actArg(XA) enable(EN_ACTARG);
   method act() enable(EN_ACT);
   method actSelf() enable(EN_ACTSELF);
   schedule (val) CF (val, actArg, act, actSelf);
   schedule (actArg) CF (actArg, act, actSelf);
   schedule (act) CF (act, actSelf);
   schedule (actSelf) C (actSelf);
endmodule

// The rules a and b never fire together, so in each module their two
// uses of a method share its port.

// a value method with an argument
(* synthesize *)
module sysPortArg(Empty);
   SubIfc s <- mkSub;
   Reg#(Bit#(2)) sel <- mkReg(0);
   Reg#(Bit#(8)) p <- mkReg(0);
   Reg#(Bit#(8)) q <- mkReg(0);
   rule a (sel == 0); p <= s.val(1); endrule
   rule b (sel == 1); q <= s.val(2); endrule
endmodule

// an action method with an argument
(* synthesize *)
module sysPortActionArg(Empty);
   SubIfc s <- mkSub;
   Reg#(Bit#(2)) sel <- mkReg(0);
   rule a (sel == 0); s.actArg(1); endrule
   rule b (sel == 1); s.actArg(2); endrule
endmodule

// an action method without arguments, called under two conditions
(* synthesize *)
module sysPortAction(Empty);
   SubIfc s <- mkSub;
   Reg#(Bit#(2)) sel <- mkReg(0);
   Reg#(Bool) x <- mkReg(False);
   Reg#(Bool) y <- mkReg(False);
   rule a (sel == 0); if (x) s.act; endrule
   rule b (sel == 1); if (y) s.act; endrule
endmodule

// a method that conflicts with itself: no conflict between a and b
(* synthesize *)
module sysSelfConflict(Empty);
   SubIfc s <- mkSub;
   Reg#(Bit#(2)) sel <- mkReg(0);
   rule a (sel == 0); s.actSelf; endrule
   rule b (sel == 1); s.actSelf; endrule
endmodule

// Calls of the set methods from two rules that fire in the same cycle:
// 1. bA calls setA and bB calls setB on one register.  Both rules fire and
//    the value of setA is kept (setB < setA).
// 2. x1 and x2 both call setA on one register and setB on another.  The set
//    methods are SBR with themselves, so both rules fire and the value of
//    the later rule (x2) is kept.
// The same is done for mkRegTwoU.

import RegTwo::*;

(* synthesize *)
module sysRegTwoCrossRule(Empty);
   RegTwo#(Bit#(8)) ab <- mkRegTwo(0);
   RegTwo#(Bit#(8)) aa <- mkRegTwo(0);
   RegTwo#(Bit#(8)) bb <- mkRegTwo(0);
   RegTwo#(Bit#(8)) uab <- mkRegTwoU;
   RegTwo#(Bit#(8)) uaa <- mkRegTwoU;
   RegTwo#(Bit#(8)) ubb <- mkRegTwoU;
   Reg#(UInt#(4)) cyc <- mkReg(0);

   (* fire_when_enabled *)
   rule bA (cyc == 0);
      ab.setA(1);
      uab.setA(1);
   endrule

   (* fire_when_enabled *)
   rule bB (cyc == 0);
      ab.setB(2);
      uab.setB(2);
   endrule

   (* fire_when_enabled, execution_order = "x1, x2" *)
   rule x1 (cyc == 0);
      aa.setA(3);
      bb.setB(5);
      uaa.setA(3);
      ubb.setB(5);
   endrule

   (* fire_when_enabled *)
   rule x2 (cyc == 0);
      aa.setA(4);
      bb.setB(6);
      uaa.setA(4);
      ubb.setB(6);
   endrule

   rule count;
      cyc <= cyc + 1;
      if (cyc == 2) begin
         $display("ab=%0d aa=%0d bb=%0d uab=%0d uaa=%0d ubb=%0d",
                  ab.get, aa.get, bb.get, uab.get, uaa.get, ubb.get);
         $finish(0);
      end
   endrule
endmodule

import Clocks::*;

interface GateIfc;
   method Action bumpA;
   method Action bumpB;
endinterface

// Each method is on its own gated input clock
(* synthesize, gate_all_clocks *)
module mkGateSub #(Clock ca, Clock cb) (GateIfc);
   Reg#(Bit#(8)) ra <- mkRegU(clocked_by ca);
   Reg#(Bit#(8)) rb <- mkRegU(clocked_by cb);

   method Action bumpA;
      ra <= ra + 1;
   endmethod

   method Action bumpB;
      rb <= rb + 1;
   endmethod
endmodule

// The same clock names, declared in the opposite order
(* synthesize, gate_all_clocks *)
module mkGateOther #(Clock cb, Clock ca) (GateIfc);
   Reg#(Bit#(8)) ra <- mkRegU(clocked_by ca);
   Reg#(Bit#(8)) rb <- mkRegU(clocked_by cb);

   method Action bumpA;
      ra <= ra + 1;
   endmethod

   method Action bumpB;
      rb <= rb + 1;
   endmethod
endmodule

// A design with only mkGateSub
(* synthesize *)
module sysGateOrderA (Empty);
   GatedClockIfc ga <- mkGatedClockFromCC(True);
   GatedClockIfc gb <- mkGatedClockFromCC(False);
   GateIfc m <- mkGateSub(ga.new_clk, gb.new_clk);

   Reg#(Bit#(8)) n <- mkReg(0);
   Reg#(Bit#(8)) firedA <- mkReg(0);

   rule do_a (n < 20);
      m.bumpA;
      firedA <= firedA + 1;
   endrule

   rule fin;
      n <= n + 1;
      if (n == 20) begin
         $display("firedA=%0d", firedA);
         $finish(0);
      end
   endrule
endmodule

// A design in which mkGateOther comes first.  The clock for bumpA is
// running and the clock for bumpB is gated off.
(* synthesize *)
module sysGateOrderB (Empty);
   GatedClockIfc ga <- mkGatedClockFromCC(True);
   GatedClockIfc gb <- mkGatedClockFromCC(False);
   GateIfc x <- mkGateOther(gb.new_clk, ga.new_clk);
   GateIfc m <- mkGateSub(ga.new_clk, gb.new_clk);

   Reg#(Bit#(8)) n <- mkReg(0);
   Reg#(Bit#(8)) firedA <- mkReg(0);
   Reg#(Bit#(8)) firedB <- mkReg(0);

   rule do_a (n < 20);
      m.bumpA;
      firedA <= firedA + 1;
   endrule

   rule do_b (n < 20);
      m.bumpB;
      firedB <= firedB + 1;
   endrule

   rule fin;
      n <= n + 1;
      if (n == 20) begin
         $display("firedA=%0d firedB=%0d", firedA, firedB);
         $finish(0);
      end
   endrule
endmodule

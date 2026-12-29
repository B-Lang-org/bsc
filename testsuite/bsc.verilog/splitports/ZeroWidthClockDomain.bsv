// Regression test verifying that the implicit condition of a zero-width value
// method is kept across a synthesis boundary: reading the method from another
// clock domain is a clock-domain crossing.

interface ZeroPeekIfc;
   method Bit#(0) peek();
   method Bit#(0) look(Bit#(0) z);
endinterface

(* synthesize *)
module mkZeroWidthClockDomainSub(ZeroPeekIfc);
   Reg#(Bit#(2)) r <- mkReg(0);

   rule tick;
      r <= r + 1;
   endrule

   method Bit#(0) peek() if (r != 3) = 0;
   method Bit#(0) look(Bit#(0) z) if (r != 2) = z;
endmodule

(* synthesize *)
module sysZeroWidthClockDomain(Clock clk2, Reset rst2, Empty ifc);
   ZeroPeekIfc s <- mkZeroWidthClockDomainSub(clocked_by clk2, reset_by rst2);
   Reg#(Bit#(8)) n <- mkReg(0);

   rule use_peek;
      n <= n + zeroExtend(s.peek) + zeroExtend(s.look(0)) + 1;
   endrule
endmodule

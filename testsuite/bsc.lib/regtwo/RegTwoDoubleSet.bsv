// Regression test for RegTwo.bs self-SBR annotations:
// setA and setB each have a single enable/data port (setA << setA, setB << setB),
// so calling either method twice in the same rule must be rejected with G0004,
// for mkRegTwo and for mkRegTwoU.

import RegTwo::*;

(* synthesize *)
module sysRegTwoDoubleSet(Empty);
   RegTwo#(Bit#(8)) r1 <- mkRegTwo(0);
   RegTwo#(Bit#(8)) r2 <- mkRegTwo(0);
   RegTwo#(Bit#(8)) u1 <- mkRegTwoU;
   RegTwo#(Bit#(8)) u2 <- mkRegTwoU;

   rule doubleA;
      r1.setA(1);
      r1.setA(2);
   endrule

   rule doubleB;
      r2.setB(1);
      r2.setB(2);
   endrule

   rule doubleUA;
      u1.setA(1);
      u1.setA(2);
   endrule

   rule doubleUB;
      u2.setB(1);
      u2.setB(2);
   endrule
endmodule

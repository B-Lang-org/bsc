// A dynamic bit selection whose index becomes a constant that is past the
// top bit of the value.  The compiler cuts a dynamic index to the bits
// that can address the value: 3 bits for a 5-bit value, here 3'b111, and
// 2 bits for a 3-bit value, here 2'b00 for a 4-bit range.  The selected
// bits are not defined, so they are unknowns for the solver.

(*synthesize*)
module sysExtractOutOfRangeTest();

   Reg#(Bit#(5)) ua <- mkReg(0);
   Reg#(Bit#(3)) ub <- mkReg(0);
   Reg#(Bit#(1)) uy <- mkReg(0);

   Reg#(Bit#(8)) uc <- mkReg(0);
   Reg#(Bit#(8)) ud <- mkReg(0);

   Bit#(4) i1 = {uy, 3'b111};

   // one unknown bit: the predicates of aa and ab are disjoint
   rule aa (ua[i1] == 1);
      uc <= uc + 1;
   endrule

   rule ab (ua[i1] == 0);
      uc <= uc + 2;
   endrule

   Bit#(3) i2 = {uy, 2'b00};
   Bit#(4) r = ub[i2 + 3 : i2];

   // an unknown range next to known bits: the predicates of ba and bb
   // are not disjoint
   rule ba (r == 4'b0101);
      ud <= ud + 1;
   endrule

   rule bb (ub[1:0] == 2'b01);
      ud <= ud + 2;
   endrule

endmodule

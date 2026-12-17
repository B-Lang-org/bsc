// Two pairs of rules.  In each pair the two conditions can hold together
// and both rules write the same register, so the rules of a pair conflict.
// When rule aa can fire (ua is 255), the addition in rule bb wraps to 0.
// When rule cc can fire (uc is 0), the 1-bit addition in rule dd has a
// term that is 0.

(*synthesize*)
module sysAddConstTest();
   Reg#(Bit#(8)) ua <- mkReg(0);
   Reg#(Bit#(8)) ub <- mkReg(0);
   Reg#(Bit#(2)) ud <- mkReg(0);

   Reg#(Bit#(1)) uc <- mkReg(0);
   Reg#(Bit#(1)) ue <- mkReg(0);
   Reg#(Bit#(2)) uf <- mkReg(0);

   rule aa (ua == 255);
      ud <= ud + 1;
   endrule

   rule bb (ub - 1 <= ua + 1 && ub <= 7);
      ud <= ud + 2;
   endrule

   rule cc (~uc == 1);
      uf <= uf + 1;
   endrule

   rule dd ((~ue | ~uc) <= (ue + uc));
      uf <= uf + 2;
   endrule

endmodule

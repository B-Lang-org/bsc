// An unsigned remainder whose dividend is 0 whenever rule aa can fire.
// The two rule conditions are mutually exclusive: when ub is 0,
// ua - (ua | ub) is 0, and 0 % uc is 0 for every non-zero uc.

(*synthesize*)
module sysModZeroDividendTest();
   Reg#(Bit#(8)) ua <- mkReg(0);
   Reg#(Bit#(8)) ub <- mkReg(0);
   Reg#(Bit#(8)) uc <- mkReg(0);
   Reg#(Bit#(2)) ud <- mkReg(0);

   rule aa (ub == 0);
      ud <= ud + 1;
   endrule

   rule bb (uc != 0 && ((ua - (ua | ub)) % uc) != 0);
      ud <= ud + 2;
   endrule

endmodule

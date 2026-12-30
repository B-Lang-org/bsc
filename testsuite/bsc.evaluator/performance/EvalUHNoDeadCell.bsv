(* synthesize *)
module sysEvalUHNoDeadCell();
   Reg#(Bit#(8)) r <- mkReg(0);

   rule incr;
      r <= r + 1;
   endrule
endmodule

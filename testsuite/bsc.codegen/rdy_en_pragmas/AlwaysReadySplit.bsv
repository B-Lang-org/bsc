// No G0006: the parts of the split method a cover every case, and no more
// urgent rule conflicts with either part.

interface Ifc;
   method Action a;
   method Bit#(8) cur;
endinterface

(* synthesize, always_ready *)
module sysAlwaysReadySplit(Ifc);
   Reg#(Bool) sel <- mkReg(False);
   Reg#(Bit#(8)) c <- mkReg(0);
   Reg#(Bit#(8)) d <- mkReg(0);

   rule flip;
      sel <= !sel;
   endrule

   method Action a;
      (* split *)
      if (sel) c <= c + 1; else d <= d + 1;
   endmethod

   method cur = c;
endmodule

interface ParamInoutIfc#(numeric type w);
   interface Inout#(Bit#(w)) io;
endinterface

(* synthesize *)
module mkParamInout #(Inout#(Bit#(w)) x) (ParamInoutIfc#(w));
   interface io = x;
endmodule

interface TopInoutIfc;
   interface Inout#(Bit#(1)) io1;
   interface Inout#(Bit#(8)) io8;
endinterface

(* synthesize *)
module sysParamInoutBSV #(Inout#(Bit#(1)) a, Inout#(Bit#(8)) b) (TopInoutIfc);
   ParamInoutIfc#(1) u1 <- mkParamInout(a);
   ParamInoutIfc#(8) u8 <- mkParamInout(b);
   interface io1 = u1.io;
   interface io8 = u8.io;
endmodule

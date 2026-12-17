// A port named after a class of SystemVerilog's built-in std package is
// part of the interface of the module, so bsc does not rename it and
// only warns (G0133).
interface SvStdPortIfc;
   method Bit#(8) mailbox;
endinterface

(* synthesize *)
module mkSvStdPort(SvStdPortIfc);
   Reg#(Bit#(8)) r <- mkReg(0);
   method mailbox = r;
endmodule

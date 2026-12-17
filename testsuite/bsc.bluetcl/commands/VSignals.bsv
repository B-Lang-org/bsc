package VSignals;

// Test input for "bpackage vsignals", which lists the Verilog port of
// every method argument, result and enable of the Verilog modules in the
// loaded packages.

interface VSigPrim;
   method Bit#(8) vsigGet(Bit#(4) addr);
   method Action  vsigPut(Bit#(8) val);
   method Bit#(8) vsigPeek(Bit#(2) sel);
endinterface

// A hand-written import with a parameter, an argument and a result, an
// enable, and a method with three copies of its ports
import "BVI" VSigPrim =
module vMkVSigPrim#(Integer depth) (VSigPrim);
   parameter DEPTH = depth;
   default_clock clk(CLK);
   default_reset rst(RST_N);
   method VSG_DOUT vsigGet(VSG_ADDR);
   method vsigPut(VSP_DIN) enable(VSP_EN);
   method VSK_DOUT vsigPeek[3](VSK_SEL);
   schedule (vsigGet, vsigPeek) CF (vsigGet, vsigPeek);
   schedule (vsigGet, vsigPeek) SB vsigPut;
   schedule vsigPut C vsigPut;
endmodule

// A recursive function, so that the package has a definition that refers
// to itself
function Integer vsigDepth(Integer n);
   return (n == 0) ? 1 : 2 * vsigDepth(n - 1);
endfunction

interface VSigIfc;
   method Action  vsigStore(Bit#(8) val);
   method Bit#(8) vsigLoad();
endinterface

// Two synthesized modules with the same interface: each is recorded in
// the package as a Verilog module, and their pairs are the same
(* synthesize *)
module mkVSigSynth1 (VSigIfc);
   Reg#(Bit#(8)) r <- mkReg(0);
   method Action vsigStore(Bit#(8) val);
      r <= val;
   endmethod
   method vsigLoad = r;
endmodule

(* synthesize *)
module mkVSigSynth2 (VSigIfc);
   VSigPrim p <- vMkVSigPrim(vsigDepth(4));
   method Action vsigStore(Bit#(8) val);
      p.vsigPut(val);
   endmethod
   method vsigLoad = p.vsigGet(0) ^ p.vsigPeek(1);
endmodule

interface VSigTopIfc;
   method Action  vsigStep(Bit#(8) val);
endinterface

// A synthesized module that instantiates the others
(* synthesize *)
module mkVSigTop (VSigTopIfc);
   VSigIfc s1 <- mkVSigSynth1;
   VSigIfc s2 <- mkVSigSynth2;
   method Action vsigStep(Bit#(8) val);
      s1.vsigStore(val);
      s2.vsigStore(s1.vsigLoad);
   endmethod
endmodule

endpackage

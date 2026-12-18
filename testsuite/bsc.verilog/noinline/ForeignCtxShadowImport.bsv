import ForeignCtxLib::*;

// A local function has the name of an imported foreign function that
// has a proviso.  The local function is called with one argument and
// the imported function is still reachable by its qualified name.
interface IfcShadowImport;
   method Bit#(8)  getLocal;
   method Bit#(16) getForeign;
endinterface

(* synthesize *)
module sysForeignCtxShadowImport(IfcShadowImport);
   function Bit#(k) vdup(Bit#(k) y) = ~y;
   method getLocal   = vdup(8'hA5);
   method getForeign = ForeignCtxLib::vdup(8'd8);
endmodule

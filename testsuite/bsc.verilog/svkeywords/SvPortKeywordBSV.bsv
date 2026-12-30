// A port may not be named after a Verilog-2001 or Verilog-2005 reserved
// word: bsc reports an error (G0105) instead of escaping the name.
// uwire is the one Verilog-2005 reserved word that BSV source can use
// as an identifier.
interface SvPortKeywordBSVIfc;
   method Bit#(8) uwire;
endinterface

(* synthesize *)
module mkSvPortKeywordBSV(SvPortKeywordBSVIfc);
   Reg#(Bit#(8)) r <- mkReg(0);
   method uwire = r;
endmodule

// A module whose Ports comment differs under -semantic-ports-comment:
// nothing uses RST_N, and only the semantic analysis labels it as a reset

(* synthesize *)
module mkESem(Reg#(Bit#(8)));
   Reg#(Bit#(8)) rg <- mkRegU;
   return rg;
endmodule

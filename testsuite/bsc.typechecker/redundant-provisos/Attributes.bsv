package Attributes;

// Attributes and module parameters that do not make a synthesis boundary do
// not turn the check off.

(* doc = "a register with an initial value" *)
module mkStore#(a init)(Reg#(a)) provisos (Bits#(a, sa), Arith#(a));
   Reg#(a) r <- mkReg(init);
   return r;
endmodule

(* deprecate = "use mkStore" *)
module mkOldStore#(a init)(Reg#(a)) provisos (Bits#(a, sa), Eq#(a));
   Reg#(a) r <- mkReg(init);
   return r;
endmodule

(* no_default_reset *)
module mkPlainStore(Reg#(a)) provisos (Bits#(a, sa), Ord#(a));
   Reg#(a) r <- mkRegU;
   return r;
endmodule

(* always_ready *)
module mkReadyStore(Reg#(a)) provisos (Bits#(a, sa), Bounded#(a));
   Reg#(a) r <- mkRegU;
   return r;
endmodule

module mkParamStore#(parameter a init)(Reg#(a)) provisos (Bits#(a, sa), Literal#(a));
   Reg#(a) r <- mkReg(init);
   return r;
endmodule

endpackage

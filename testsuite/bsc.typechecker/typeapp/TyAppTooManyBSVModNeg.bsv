// BSV module mkHelper has 1 user type variable `t`; implicit `_m__` and `_c__`
// from `IsModule` are compiler-synthesized and not addressable via #(type ...) (T0179).
module mkHelper(Reg#(t) r, Empty ifc) provisos (Bits#(t, 8));
endmodule

module sysTyAppTooManyBSVModNeg();
    Reg#(UInt#(8)) r <- mkReg(0);
    Empty e <- mkHelper#(type UInt#(8), type Module)(r);
endmodule

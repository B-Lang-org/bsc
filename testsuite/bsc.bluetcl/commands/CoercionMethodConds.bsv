package CoercionMethodConds;

typedef struct {
    Bit#(4) upper;
    Bit#(4) lower;
} Nibbles deriving (Bits, Eq);

interface Source;
    method Bit#(8) value;
endinterface

import "BVI" CoercionMethodCondsSource =
module mkExternalSource(Source);
    default_clock clk(CLK, (*unused*) CLK_GATE);
    default_reset no_reset;
    method DOUT value;
    schedule (value) CF (value);
endmodule

// Not synthesized: with -keep-method-conds the evaluator rewrites the value
// of this method to record positions. The method reads the value of the
// imported module as a struct and packs it again.
module mkTypedSource(Source);
    Source ext <- mkExternalSource;
    method Bit#(8) value;
        Nibbles n = unpack(ext.value);
        return pack(n);
    endmethod
endmodule

(* synthesize *)
module mkMethodCondsType(Empty);
    Source src <- mkTypedSource;
    Reg#(Bit#(8)) out <- mkRegU;
    rule copy;
        out <= src.value;
    endrule
endmodule

endpackage

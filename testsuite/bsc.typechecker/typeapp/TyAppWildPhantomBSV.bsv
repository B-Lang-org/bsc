import Vector::*;

typedef a TypeArg#(type t, type a);

function TypeArg#(t, Bit#(16)) bitWidthBSV() provisos (Bits#(t, n));
    return fromInteger(valueOf(n));
endfunction

function Bit#(8) pairPackBSV(a x, b y) provisos (Bits#(a, sa), Bits#(b, 8));
    return pack(y);
endfunction

(* synthesize *)
module sysTyAppWildPhantomBSV();
    Reg#(Bool) done <- mkReg(False);
    rule run (!done);
        Bit#(16) w = bitWidthBSV#(type Vector#(4, UInt#(8)))();
        Bit#(8) p = pairPackBSV#(type _, type UInt#(8))(True, 66);
        Vector#(2, Bool) v = replicate(True);
        let v2 = id#(type Vector#(_, Bool))(v);
        $display("w=%0d p=%0d v0=%0d", w, p, pack(head(v2)));
        done <= True;
        $finish(0);
    endrule
endmodule

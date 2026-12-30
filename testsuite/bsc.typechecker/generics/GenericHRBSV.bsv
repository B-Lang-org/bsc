typedef struct {
    function Bit#(sa) packIt(a x) provisos (Bits#(a, sa));
    UInt#(8) tag;
} PolyBSV;

function t roundTrip(t x) provisos (Generic#(t, r));
    return to(from(x));
endfunction

(* synthesize *)
module sysGenericHRBSV();
    rule test;
        PolyBSV s0 = PolyBSV { packIt: pack, tag: 99 };
        PolyBSV s1 = roundTrip(s0);
        $display("b=%0h u=%0h tag=%0d", s1.packIt(True), s1.packIt(8'h5A), s1.tag);
        $finish(0);
    endrule
endmodule

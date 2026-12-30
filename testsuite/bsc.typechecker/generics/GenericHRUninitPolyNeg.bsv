typedef struct {
    function a ident(a x);
    function Bit#(sa) packIt(a x) provisos (Bits#(a, sa));
    UInt#(8) tag;
} PolyBSV;

// a read of the unassigned polymorphic field
(* synthesize *)
module sysGenericHRUninitPolyNeg();
    rule test;
        PolyBSV u;
        u.tag = 5;
        $display("%0d", u.ident(8'h11));
        $finish(0);
    endrule
endmodule

typedef struct {
    function a ident(a x);
    function Bit#(sa) packIt(a x) provisos (Bits#(a, sa));
    UInt#(8) tag;
} PolyBSV;

// a read of the unassigned field that has a proviso
(* synthesize *)
module sysGenericHRUninitProvisoNeg();
    rule test;
        PolyBSV u;
        u.tag = 5;
        $display("%0h", u.packIt(8'h11));
        $finish(0);
    endrule
endmodule

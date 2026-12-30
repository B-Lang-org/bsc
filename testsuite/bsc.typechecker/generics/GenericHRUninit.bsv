typedef struct {
    function a ident(a x);
    function Bit#(sa) packIt(a x) provisos (Bits#(a, sa));
    UInt#(8) tag;
} PolyBSV;

function t roundTrip(t x) provisos (Generic#(t, r));
    return to(from(x));
endfunction

// The fields that are polymorphic or have a proviso are left unassigned.
// Reading only the assigned field is not an error, also after a trip
// through the generic representation.
(* synthesize *)
module sysGenericHRUninit();
    rule test;
        PolyBSV u;
        u.tag = 5;
        PolyBSV v = roundTrip(u);
        $display("tag=%0d %0d", u.tag, v.tag);
        $finish(0);
    endrule
endmodule

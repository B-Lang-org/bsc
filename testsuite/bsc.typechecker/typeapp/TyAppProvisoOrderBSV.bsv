typeclass PickBSV#(type a, type c)
    dependencies (a determines c);
    function c pickDefBSV(a x);
endtypeclass

instance PickBSV#(Bool, UInt#(8));
    function UInt#(8) pickDefBSV(Bool b) = b ? 40 : 5;
endinstance

function Bit#(8) sumBSV(a x, p extra) provisos (Bits#(p, 8), PickBSV#(a, p));
    return pack(pickDefBSV(x)) + pack(extra);
endfunction

function Bit#(8) viaProvisoBSV(a x) provisos (PickBSV#(a, c), Bits#(c, 8));
    return pack(pickDefBSV(x));
endfunction

(* synthesize *)
module sysTyAppProvisoOrderBSV();
    Reg#(Bool) done <- mkReg(False);
    rule run (!done);
        Bit#(8) r1 = sumBSV#(type Bool, type UInt#(8))(True, 2);
        Bit#(8) r2 = viaProvisoBSV#(type Bool, type UInt#(8))(True);
        $display("r1=%0d r2=%0d", r1, r2);
        done <= True;
        $finish(0);
    endrule
endmodule

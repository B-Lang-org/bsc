import TyAppClassDefaultLibBSV::*;

// the default of twiceCode comes from the imported typeclass
instance Code#(UInt#(4));
    function Bit#(8) code(UInt#(4) x) = zeroExtend(pack(x));
endinstance

(* synthesize *)
module sysTyAppClassDefaultImportBSV();
    Reg#(Bool) done <- mkReg(False);
    rule run (!done);
        UInt#(4) five = 5;
        $display("%0d %0d", twiceCode#(type Bool)(True), twiceCode#(type UInt#(4))(five));
        done <= True;
        $finish(0);
    endrule
endmodule

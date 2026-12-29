// The types of the arguments come before the result type.
function b convBSV(a x) provisos (Bits#(a, sa), Bits#(b, sb), Add#(sa, k, sb));
    return unpack(zeroExtend(pack(x)));
endfunction

interface Conv;
    method b conv(a x) provisos (Bits#(a, sa), Bits#(b, sb), Add#(sa, k, sb));
endinterface

(* synthesize *)
module sysTyAppResultTypeBSV();
    Reg#(Bool) done <- mkReg(False);
    Conv c = interface Conv;
                 method conv(x) = convBSV(x);
             endinterface;
    rule run (!done);
        UInt#(8) v = convBSV#(type UInt#(4), type UInt#(8))(3);
        UInt#(8) w = c.conv#(type UInt#(4), type UInt#(8))(5);
        $display("%0d %0d", v, w);
        done <= True;
        $finish(0);
    endrule
endmodule

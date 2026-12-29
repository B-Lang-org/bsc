// The types of the arguments come before the result type: the first type
// argument is not the result type.
function b convBSV(a x) provisos (Bits#(a, sa), Bits#(b, sb), Add#(sa, k, sb));
    return unpack(zeroExtend(pack(x)));
endfunction

function UInt#(8) bad(UInt#(4) x);
    return convBSV#(type UInt#(8), type UInt#(4))(x);
endfunction

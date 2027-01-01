package UnbasedUnsizedBSV;

Bit#(8)  zeros8  = '0;
Bit#(8)  ones8   = '1;
Bit#(32) zeros32 = '0;
Bit#(32) ones32  = '1;

// Width inferred from function argument context
function Bool isAllZeros(Bit#(8) x);
    return (x == '0);
endfunction

function Bool isAllOnes(Bit#(8) x);
    return (x == '1);
endfunction

// '0 in pattern position
function String describeZero(Bit#(8) x);
    case (x)
        '0: return "all zeros";
        default: return "nonzero";
    endcase
endfunction

// unpack gets a value of some other Bits type
UInt#(8) onesU = unpack('1);

endpackage

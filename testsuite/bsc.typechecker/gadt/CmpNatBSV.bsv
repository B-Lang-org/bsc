function Bit#(b) fitBitsBSV(Bit#(a) x);
    NatCmp#(a, b) c = cmpNat;
    case (c) matches
        tagged NatLt: return zeroExtend(x);
        tagged NatEq: return x;
        tagged NatGt: return truncate(x);
    endcase
endfunction

(* synthesize *)
module sysCmpNatBSV();
    Reg#(Bool) done <- mkReg(False);
    rule run (!done);
        Bit#(8) widen = fitBitsBSV(4'hA);
        Bit#(8) same  = fitBitsBSV(8'h5C);
        Bit#(8) trunc = fitBitsBSV(12'hABC);
        $display("widen=%0h same=%0h trunc=%0h", widen, same, trunc);
        done <= True;
        $finish(0);
    endrule
endmodule

import ExistPermuteProvisos::*;

function UInt#(16) sumBSV(PackPair p);
    case (p) matches
        tagged PackIt { _1: .x, _2: .y }:
            return (x == x && y == y) ? fromInteger(bitLen(x) + bitLen(y)) : 0;
    endcase
endfunction

(* synthesize *)
module sysGadtBSVStructPat();
    Reg#(Bool) done <- mkReg(False);
    rule r (!done);
        PackPair p = tagged PackIt { _1: 8'h34, _2: 4'hC };
        $display("bsv_pair=%0d", sumBSV(p));
        done <= True;
        $finish(0);
    endrule
endmodule

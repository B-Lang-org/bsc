typedef union tagged {
    a ChooseL;
    b ChooseR;
    struct { a cnL; b cnR; } ChooseNamed;
} Choice#(type a, type b) deriving (Bits, Eq);

typedef struct {
    a fstB;
    b sndB;
} PairBox#(type a, type b) deriving (Bits, Eq);

(* synthesize *)
module sysTyAppConStructBSV();
    Reg#(Bool) done <- mkReg(False);
    rule run (!done);
        let c1 = tagged ChooseR#(type Bool, type UInt#(8)) 17;
        let c2 = tagged ChooseNamed#(type Bool, type UInt#(8)) { cnL: True, cnR: 23 };
        let pb = PairBox#(type Bool, type UInt#(8)) { fstB: True, sndB: 31 };
        UInt#(8) v1 = (case (c1) matches tagged ChooseR .u: return u; default: return 0; endcase);
        UInt#(8) v2 = (case (c2) matches tagged ChooseNamed .s: return s.cnR; default: return 0; endcase);
        $display("v1=%0d v2=%0d pb=%0d", v1, v2, pb.sndB);
        done <= True;
        $finish(0);
    endrule
endmodule

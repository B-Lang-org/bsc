import TyAppProvisoWrittenLib::*;

function Tuple2#(Integer, Integer) bw2(Bit#(n) x, Bit#(m) y)
    provisos (Add#(n, 1, n1), Add#(m, 2, m2));
    return tuple2(valueOf(n1), valueOf(m2));
endfunction

(* synthesize *)
module sysTyAppProvisoWrittenBSV();
    Reg#(Bool) done <- mkReg(False);
    rule run (!done);
        match {.a1, .a2, .a3} = t3#(type 4, type 8, type 16, type 5, type 10, type 19)(0, 0, 0);
        $display("t3 %0d %0d %0d", a1, a2, a3);
        match {.b1, .b2, .b3} = r3#(type Bit#(2), type Bit#(3), type 8, type 2, type 3)(0, 0);
        $display("r3 %0d %0d %0d", b1, b2, b3);
        match {.g1, .g2} = bw2#(type 4, type 8, type 5, type 10)(0, 0);
        $display("bw2 %0d %0d", g1, g2);
        done <= True;
        $finish(0);
    endrule
endmodule

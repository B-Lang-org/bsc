function Reg#(a) elevenReg() provisos (Literal#(a));
    return (interface Reg;
                method a _read() = 11;
                method Action _write(a x) = noAction;
            endinterface);
endfunction

(* synthesize *)
module sysTyAppVarBSV();
    Reg#(UInt#(8)) r <- mkReg#(type UInt#(8))(11);
    Reg#(Bool) done <- mkReg(False);

    rule run (!done);
        function t localId(t x) = x;
        Bit#(8) b1 = pack#(type UInt#(8))(73);
        UInt#(8) u1 = localId#(type UInt#(8))(29);
        UInt#(8) rv = (elevenReg#(type UInt#(8))() + r) - 11;
        $display("b1=%0d u1=%0d rv=%0d", b1, u1, rv);
        done <= True;
        $finish(0);
    endrule
endmodule

typedef struct {
    function Bit#(8) conv(b val) provisos (Bits#(b, 8));
} WorkerBSV;

typeclass TagOfBSV#(type a);
    function Tuple2#(a, b) tagPairBSV(a tag, b val);
endtypeclass

instance TagOfBSV#(Bool);
    function Tuple2#(Bool, b) tagPairBSV(Bool tag, b val);
        return tuple2(tag, val);
    endfunction
endinstance

(* synthesize *)
module sysTyAppFieldMethodBSV();
    Reg#(Bool) done <- mkReg(False);

    rule run (!done);
        function Bit#(8) doConv(b val) provisos (Bits#(b, 8)) = pack(val);
        WorkerBSV w = WorkerBSV { conv: doConv };
        Tuple2#(Bool, UInt#(8)) p = tagPairBSV#(type Bool, type UInt#(8))(True, 30);
        Bit#(8) v1 = w.conv#(type UInt#(8))(34) + (tpl_1(p) ? pack(tpl_2(p)) : 0);
        $display("v1=%0d", v1);
        done <= True;
        $finish(0);
    endrule
endmodule

import TyAppGadtCon::*;

(* synthesize *)
module sysTyAppGadtConBSV ();
    rule run;
        Bit#(8) s1 = readSwap(tagged Swap#(type Bit#(8), type Bool)(8'd41, True));
        Bit#(8) s2 = readBoth(tagged Both#(type Bit#(8))(8'd10));
        Bool ok1   = readWrap(tagged WrapMaybe#(type Bool)(tagged Valid True));
        UInt#(8) h1 = (mkHolder(?)).polyId#(type UInt#(8))(8'd33);
        $display("s1=%0d s2=%0d ok1=%0d h1=%0d", s1, s2, ok1, h1);
        $finish(0);
    endrule
endmodule

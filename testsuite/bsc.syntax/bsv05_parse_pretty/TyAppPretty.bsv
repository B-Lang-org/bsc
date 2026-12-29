package TyAppPretty;

typedef struct {
    a val;
} Box#(type a) deriving (Bits, Eq);

typedef union tagged {
    a One;
    void None;
} Tagged#(type a) deriving (Bits, Eq);

function Action tick(Reg#(t) r, t x);
    action
        r <= x;
    endaction
endfunction

module mkTyAppPretty(Empty);
    Reg#(UInt#(8)) r <- mkReg#(type UInt#(8))(0);
    rule step;
        Bit#(8) b = pack#(type UInt#(8))(42);
        Box#(Bool) bx = Box#(type Bool) { val: True };
        Tagged#(Bool) u1 = tagged One#(type Bool) bx.val;
        Tagged#(Bool) u2 = tagged None#(type Bool);
        Bool sel = (Box#(type Bool) { val: True }).val;
        tick#(type _)(r, unpack#(type UInt#(8))(b));
        if (u1 != u2 && sel)
            $finish(0);
    endrule
endmodule

endpackage

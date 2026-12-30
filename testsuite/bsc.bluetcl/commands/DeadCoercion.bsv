package DeadCoercion;

typedef struct {
    Bit#(32) high;
    Bit#(32) low;
} Halves deriving (Bits, Eq);

// The rule can never fire, so its logic is not part of the module. That
// logic is read as a struct, and every stage of it uses the stage before
// twice: written out as a tree it has more than 2^16 nodes.
(* synthesize *)
module mkDeadCoercion(Empty);
    Reg#(Halves) r <- mkRegU;
    Reg#(Bit#(32)) x <- mkRegU;

    rule never (False);
        Bit#(32) v = x;
        for (Integer i = 0; i < 16; i = i + 1)
            v = (v << 1) ^ (v >> 3);
        Halves h = unpack({v, v});
        r <= h;
    endrule

    rule count;
        x <= x + 1;
    endrule
endmodule

endpackage

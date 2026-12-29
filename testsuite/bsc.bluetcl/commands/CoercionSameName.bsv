package CoercionSameName;

typedef struct {
    Bit#(4) upper;
    Bit#(4) lower;
} Nibbles deriving (Bits, Eq);

interface SameName;
    method Action put(Bit#(8) x);
    method Bit#(4) low;
endinterface

// The argument port put_x has 8 bits and is read as a struct. The wire
// instance of the same name carries 4 other bits. (The Verilog back end
// rejects the name clash, so this is a Bluesim elaboration.)
(* synthesize *)
module mkSameName(SameName);
    RWire#(Bit#(4)) put_x <- mkRWire;
    Reg#(Nibbles) r <- mkRegU;
    method Action put(Bit#(8) x);
        Nibbles n = unpack(x);
        r <= n;
        put_x.wset(x[3:0]);
    endmethod
    method Bit#(4) low = fromMaybe(0, put_x.wget);
endmodule

endpackage

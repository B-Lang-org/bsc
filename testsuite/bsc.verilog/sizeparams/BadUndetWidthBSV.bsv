// The width of the argument is half of the size parameter.  No proviso
// gives it by sums of the parameters alone.
typedef struct { Bit#(w) a; } HalfW#(numeric type w);

instance Bits#(HalfW#(w), sz) provisos (Mul#(sz, 2, w), Add#(sz, x__, w));
   function Bit#(sz) pack(HalfW#(w) x) = truncate(x.a);
   function HalfW#(w) unpack(Bit#(sz) b) = HalfW { a: zeroExtend(b) };
endinstance

interface HalfIfc#(numeric type w);
   method Bit#(w) val;
endinterface

(* synthesize *)
module mkBadUndetWidth#(HalfW#(w) x) (HalfIfc#(w)) provisos (Mul#(sz, 2, w), Add#(sz, x__, w));
   method val = x.a;
endmodule

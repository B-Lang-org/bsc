import Vector::*;
typedef struct { Bit#(1) h; Bit#(1) l; } K deriving (Bits);
(* synthesize *)
module mkPackedConstIndex(Empty);
   Vector#(4, Reg#(Bit#(8))) rs <- replicateM(mkRegU);
   K k = K { h: 1, l: 0 };
   rule r; rs[pack(k)] <= 5; endrule
endmodule

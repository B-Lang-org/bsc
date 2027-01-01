package LazyGenWithHold;
import Vector::*;

typedef struct { Bit#(8) raw; } Item;

instance Bits#(Item, 8);
   function Bit#(8) pack(Item x) = message("ENTERED-PACK", x.raw);
   function Item unpack(Bit#(8) v) = message("ENTERED-UNPACK", Item { raw: v });
endinstance

function Bit#(8) spin(Bit#(16) n) =
   (n == 0) ? 8'd1 : (spin(n - 1) ^ spin(n - 1));

// Checking predicate freedom on a Vector built with genWith inspects
// unevaluated element thunks syntactically rather than forcing them,
// so unindexed elements containing expensive recursion never unfold.
(* synthesize *)
module mkLazyGenWithHold(Empty);
   Reg#(Item) src <- mkRegU;
   Reg#(Item) dst <- mkRegU;

   function Item elemAt(Integer idx) =
      (idx == 0) ? src : Item { raw: spin(20) };

   rule rl_sel0;
      Vector#(4, Item) v = genWith(elemAt);
      Vector#(4, Item) w = unpack(pack(v));
      dst <= w[0];
   endrule
endmodule
endpackage

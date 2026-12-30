package UndetContainerHold;
import Vector::*;

typedef struct { Bit#(8) raw; } Item;

instance Bits#(Item, 8);
   function Bit#(8) pack(Item x) = message("ENTERED-PACK", x.raw);
   function Item unpack(Bit#(8) v) = message("ENTERED-UNPACK", Item { raw: v });
endinstance

// Containers holding undetermined elements (newVector slots and Invalid
// tagged-union payloads) carry no implicit conditions, so pack/unpack
// round trips hold and cancel without elaborating the instance methods.
(* synthesize *)
module mkUndetContainerHold(Empty);
   Vector#(2, Reg#(Item)) rs <- replicateM(mkRegU);
   Reg#(Item) dst1 <- mkRegU;
   Reg#(Bit#(8)) dst2 <- mkRegU;

   rule rl_copy;
      Vector#(4, Maybe#(Item)) v = newVector;
      v[0] = tagged Invalid;
      v[1] = tagged Valid rs[1];
      Vector#(4, Maybe#(Item)) w = unpack(pack(v));
      Vector#(2, Maybe#(Item)) inv0 = replicate(tagged Invalid);
      Vector#(2, Maybe#(Item)) inv = unpack(pack(inv0));
      dst1 <= fromMaybe(?, w[1]);
      dst2 <= (isValid(w[0]) || isValid(inv[0])) ? 8'd1 : 8'd0;
   endrule
endmodule
endpackage

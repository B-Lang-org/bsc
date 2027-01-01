// The index of an array is a constant behind a pack.  It selects one element, so
// the other element is not evaluated.

typedef struct { Bit#(2) v; } Idx deriving (Bits, Eq);

instance Literal#(Idx);
   function Idx fromInteger(Integer n) = Idx { v: fromInteger(n) };
   function Bool inLiteralRange(Idx a, Integer n) = n >= 0 && n < 4;
endinstance

instance PrimIndex#(Idx, 2);
   function Bool isStaticIndex(Idx x) = False;
   function Integer toStaticIndex(Idx x) = 0;
   function Bit#(2) toDynamicIndex(Idx x) = pack(x);
endinstance

(* synthesize *)
module mkPackedConstArrayIndex(Empty);
   Reg#(Bit#(8)) r <- mkReg(0);
   Bit#(8) a[2];
   a[0] = error("element 0 is not selected");
   a[1] = 8'h42;
   Idx k = Idx { v: 1 };

   rule go;
      r <= a[k];
   endrule
endmodule

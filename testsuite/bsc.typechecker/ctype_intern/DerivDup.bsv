package DerivDup;

typedef struct { Bit#(8) v; } T deriving (Bits);

instance Bits#(T, 8);
   function pack(x) = x.v;
   function unpack(b) = T { v: b };
endinstance

endpackage

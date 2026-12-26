typeclass Byte#(type a) provisos (Bits#(a, 8));
   function a fromByte(Bit#(8) x);
endtypeclass

// The superclass asks for a size of 8 bits
instance Byte#(Bit#(4));
   function Bit#(4) fromByte(Bit#(8) x) = truncate(x);
endinstance

typedef struct { Bit#(8) v; } MyNum deriving (Bits, Eq);

// There is no instance of Literal, the superclass of Arith in the Prelude
instance Arith#(MyNum);
   function MyNum \+ (MyNum x, MyNum y) = MyNum { v: x.v + y.v };
endinstance

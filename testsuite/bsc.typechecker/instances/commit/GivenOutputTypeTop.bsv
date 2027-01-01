import GivenOutputType::*;

typedef struct { Bit#(1) dummy; } Tag deriving (Bits, Eq);

instance D#(Tag);
   function Bit#(8) dval(Tag t) = 8'hAA;
endinstance

instance C#(Tag, Int#(8));
   function Bit#(8) getC(Tag t) = 8'h55;
   function Int#(8) valC(Tag t) = 8'h55;
endinstance

interface GivenOutputTypeTop;
   method Bit#(8) out1();
   method Bit#(8) out2();
   method Int#(8) out3();
   method Int#(8) out4();
endinterface

(* synthesize *)
module mkGivenOutputTypeTop(GivenOutputTypeTop);
   Maybe#(Tag) m = tagged Valid (Tag { dummy: 0 });
   method out1 = f1(m);
   method out2 = f2(m);
   method out3 = g1(m);
   method out4 = g2(m);
endmodule

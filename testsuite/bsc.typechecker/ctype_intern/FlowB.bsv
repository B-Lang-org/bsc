package FlowB;

import Vector::*;
import FlowA::*;

function Maybe#(Bool) thirdUse(Bool b) = firstUse(!b);

(* synthesize *)
module mkB (IfcA);
   Reg#(Maybe#(Bool)) r <- mkReg(tagged Invalid);
   Reg#(Vector#(4, Bool)) w <- mkRegU;
   method Maybe#(Bool) get() = r;
   method Action put(Vector#(4, Bool) v);
      w <= v;
      r <= thirdUse(v[0]);
   endmethod
endmodule

endpackage

import FIFO::*;
import Probe::*;

module mkCommentBlankLineSub (Reg#(Bool));
   Reg#(Bool) r <- mkRegU;
   return r;
endmodule

(* synthesize *)
module mkCommentBlankLine ();
   (* doc = "On a register\n\nafter an empty line" *)
   Reg#(Bool) r1 <- mkRegU;

   (* doc = "On a submodule\n\nafter an empty line" *)
   FIFO#(Bool) f1 <- mkFIFO;

   (* doc = "On an inlined module\n\nafter an empty line" *)
   Reg#(Bool) s1 <- mkCommentBlankLineSub;

   (* doc = "On a probe\n\nafter an empty line" *)
   Probe#(Bool) p1 <- mkProbe;

   rule flip;
      r1 <= !r1;
      s1 <= r1;
      f1.enq(r1);
      p1 <= r1;
   endrule
endmodule

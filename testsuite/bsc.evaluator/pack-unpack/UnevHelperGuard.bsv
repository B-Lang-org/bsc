package UnevHelperGuard;
import FIFO::*;
import Vector::*;

function Bit#(4) readFifo(FIFO#(Bit#(4)) q) = q.first;

// A Vector built with genWith whose unindexed element calls a helper
// reading a guarded method (still unevaluated in HUnev when pack runs)
// is spotted syntactically and unfolded eagerly, keeping the FIFO guard.
(* synthesize *)
module mkUnevHelperGuard(Empty);
   FIFO#(Bit#(4)) f <- mkFIFO;
   Reg#(Bit#(4)) r <- mkRegU;
   Reg#(Bit#(4)) dst <- mkRegU;

   function Bit#(4) elemAt(Integer idx) =
      (idx == 0) ? r : readFifo(f);

   rule rl_sel0;
      Vector#(2, Bit#(4)) v = genWith(elemAt);
      Vector#(2, Bit#(4)) w = unpack(pack(v));
      dst <= w[0];
   endrule
endmodule
endpackage

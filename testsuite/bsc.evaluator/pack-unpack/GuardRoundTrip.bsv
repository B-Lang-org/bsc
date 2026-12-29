package GuardRoundTrip;
import FIFO::*;
import Vector::*;

// A vector whose elements carry implicit conditions (FIFO.first) is not
// held by pack: pack unfolds eagerly, so the rule retains the implicit
// conditions of all three FIFOs and does not fire while fs[0] and fs[2]
// remain empty.
(* synthesize *)
module sysGuardRoundTrip (Empty);
   Vector#(3, FIFO#(Bit#(4))) fs <- replicateM(mkFIFO);
   Reg#(Bit#(4)) x <- mkReg(0);
   Reg#(Bit#(4)) n <- mkReg(0);
   function Bit#(4) firstOf(FIFO#(Bit#(4)) q) = q.first;

   // only the middle FIFO ever gets data
   rule feed (n < 3);
      fs[1].enq(n + 5);
   endrule

   rule use_middle;
      Vector#(3, Bit#(4)) v = map(firstOf, fs);
      Vector#(3, Bit#(4)) w = unpack(pack(v));
      x <= w[1];
      fs[1].deq;
      $display("use_middle fired with %0d", w[1]);
   endrule

   rule tick;
      n <= n + 1;
      if (n == 8) begin
         $display("done");
         $finish(0);
      end
   endrule
endmodule
endpackage

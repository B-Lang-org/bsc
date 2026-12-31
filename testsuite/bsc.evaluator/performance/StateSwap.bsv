// Each step swaps two states or not, by a register of its own.  What is
// known about the registers of the later steps does not decide anything in
// the earlier ones, and the number of paths to an earlier state doubles with
// each step.  So the push has to use the result for one path again for the
// others.  The simulation checks that this gives the right values.

import LFSR :: *;
import Vector :: *;

typedef 32 Steps;

(* synthesize *)
module sysStateSwap(Empty);
   Vector#(Steps, Reg#(Bool)) swap <- replicateM(mkReg(False));
   Reg#(Bool) known <- mkReg(False);
   Reg#(Bit#(9)) count <- mkReg(0);
   LFSR#(Bit#(32)) random <- mkLFSR_32;

   Bit#(4) a = known ? 3 : 5;
   Bit#(4) b = 12;
   for (Integer i = 0; i < valueOf(Steps); i = i + 1) begin
      Bit#(4) c = swap[i] ? b : a;
      b = swap[i] ? a : b;
      a = c;
   end

   // the first state comes back after an even number of steps that swap
   function Bool xor2(Bool x, Bool y) = (x != y);
   Bool isFirst = !fold(xor2, readVReg(swap));

   rule check (msb(count) == 0);
      if ((a == 3) != (known && isFirst) || (a < 7) != isFirst)
         $display("wrong result for %b, %b", pack(readVReg(swap)), known);
      writeVReg(swap, unpack(random.value));
      random.next;
      known <= !known;
      count <= count + 1;
   endrule

   rule done (msb(count) == 1);
      $display("checked %0d inputs", count);
      $finish(0);
   endrule
endmodule

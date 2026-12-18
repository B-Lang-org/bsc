import Vector::*;

// The pack of a vector is a chain of concatenations, each of which adds
// elements to the result of the one before.
(* synthesize *)
module sysWideConcatOnce();
   Vector#(8, Reg#(Bit#(65))) sources;
   for (Integer i = 0; i < 8; i = i + 1)
      sources[i] <- mkReg(fromInteger(2**64 + i * 17));

   rule test;
      Bit#(520) value = pack(readVReg(sources));
      $display("%h", value);
      $finish(0);
   endrule
endmodule

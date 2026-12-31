import Vector::*;
import SplitVector::*;

interface WideConcatTupleSource;
   method SplitVector#(127, Bit#(65)) value;
endinterface

// The result has one output port per element, so it is assigned as a tuple
// of 127 parts.
(* synthesize *)
module mkWideConcatTupleSource(WideConcatTupleSource);
   Vector#(127, Reg#(Bit#(65))) sources;
   for (Integer i = 0; i < 127; i = i + 1)
      sources[i] <- mkReg(fromInteger(2**64 + i * 17));

   method value = SplitVector(readVReg(sources));
endmodule

(* synthesize *)
module sysWideConcatTuple();
   WideConcatTupleSource source <- mkWideConcatTupleSource;
   Reg#(Bit#(8)) index <- mkReg(0);

   rule test;
      Vector#(127, Bit#(65)) values = unSplitVector(source.value);
      Bit#(65) expected = 65'h10000000000000000 + zeroExtend(index) * 17;
      if (values[index] != expected) begin
         $display("FAIL: element %0d", index);
         $finish(1);
      end
      else if (index == 126) begin
         $display("PASS");
         $finish(0);
      end
      index <= index + 1;
   endrule
endmodule

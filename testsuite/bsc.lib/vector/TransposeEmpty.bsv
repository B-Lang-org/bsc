import List::*;
import Vector::*;

// The transpose of an empty Vector or List of rows has one empty element for
// each column

(* synthesize *)
module sysTransposeEmpty (Empty);
   Vector#(0, Vector#(3, Bit#(8))) v = newVector;
   Vector#(3, Vector#(0, Bit#(8))) vt = transpose(v);

   Vector#(3, Vector#(0, Bit#(8))) w = replicate(newVector);
   Vector#(0, Vector#(3, Bit#(8))) wt = transpose(w);

   List#(Vector#(3, Bit#(8))) l = Nil;
   Vector#(3, List#(Bit#(8))) lt = transposeLN(l);

   function Integer len(Vector#(n, t) x) = valueOf(n);

   rule test;
      for (Integer i = 0; i < 3; i = i + 1)
         $display("%0d: %0d %0d", i, len(vt[i]), List::length(lt[i]));
      $display("%0d", len(wt));
      $finish(0);
   endrule
endmodule

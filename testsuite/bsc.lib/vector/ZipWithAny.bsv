// zipWithAny, zipAny and zipWithAny3 of Vectors of different lengths.  The
// result has the length of the shortest argument, whichever argument that is.
import Vector::*;

(* synthesize *)
module sysZipWithAny();
   function Bit#(8) add8(Bit#(8) x, Bit#(8) y) = x + y;
   function Bit#(8) add3(Bit#(8) x, Bit#(8) y, Bit#(8) z) = x + y + z;
   function Bit#(8) addPair(Bit#(8) x, Tuple2#(Bit#(8), Bit#(8)) p) = x + tpl_1(p) + tpl_2(p);
   function Bit#(8) elem(Integer i) = fromInteger(i) + 1;

   Vector#(4, Bit#(8)) a4 = genWith(elem);
   Vector#(2, Bit#(8)) b2 = replicate(8'h10);
   Vector#(3, Bit#(8)) c3 = replicate(8'h20);

   Vector#(2, Bit#(8)) longFirst  = zipWithAny(add8, a4, b2);
   Vector#(2, Bit#(8)) shortFirst = zipWithAny(add8, b2, a4);
   Vector#(2, Tuple2#(Bit#(8), Bit#(8))) pairs = zipAny(a4, b2);
   Vector#(2, Bit#(8)) three1 = zipWithAny3(add3, a4, c3, b2);
   Vector#(2, Bit#(8)) three2 = zipWithAny3(add3, b2, a4, c3);

   rule r;
      // each fold visits every element of the result
      $display("longFirst  pack=%h fold=%h", pack(longFirst), foldl(add8, 0, longFirst));
      $display("shortFirst pack=%h fold=%h", pack(shortFirst), foldl(add8, 0, shortFirst));
      $display("pairs      pack=%h fold=%h", pack(pairs), foldl(addPair, 0, pairs));
      $display("three1     pack=%h fold=%h", pack(three1), foldl(add8, 0, three1));
      $display("three2     pack=%h fold=%h", pack(three2), foldl(add8, 0, three2));
      $display("lengths    %0d %0d", List::length(toList(longFirst)), List::length(toList(three1)));
      $finish(0);
   endrule
endmodule

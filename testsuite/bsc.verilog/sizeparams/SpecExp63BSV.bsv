// An exponent of 63 inside a size: TExp#(63) is 2^63, which is a valid
// unsigned 64-bit size.  The ports stay narrow.
interface Exp63Ifc#(numeric type w);
   method Bit#(TLog#(TExp#(w))) id(Bit#(TLog#(TExp#(w))) x);
   method Bit#(TLog#(TAdd#(TExp#(w),1))) id1(Bit#(TLog#(TAdd#(TExp#(w),1))) x);
endinterface

(* synthesize *)
module mkExp63(Exp63Ifc#(w));
   method id(x) = x;
   method id1(x) = x + 1;
endmodule

// a size argument of 2^63, from a parameterized parent and from the top module
interface Exp63LeafIfc#(numeric type n);
   method Bit#(TLog#(n)) f(Bit#(TLog#(n)) x);
endinterface

(* synthesize *)
module mkExp63Leaf(Exp63LeafIfc#(n));
   method f(x) = ~x;
endmodule

interface Exp63MidIfc#(numeric type w);
   method Bit#(TLog#(TExp#(w))) g(Bit#(TLog#(TExp#(w))) x);
endinterface

(* synthesize *)
module mkExp63Mid(Exp63MidIfc#(w));
   Exp63LeafIfc#(TExp#(w)) l <- mkExp63Leaf;
   method g(x) = l.f(x);
endmodule

(* synthesize *)
module sysSpecExp63BSV(Empty);
   Exp63Ifc#(63) a <- mkExp63;
   Exp63Ifc#(5) b <- mkExp63;
   Exp63MidIfc#(63) c <- mkExp63Mid;
   Exp63MidIfc#(5) d <- mkExp63Mid;
   Exp63LeafIfc#(TExp#(63)) e <- mkExp63Leaf;
   rule r;
      $display("id=%0d %0d id1=%0d %0d", a.id(99), b.id(9), a.id1(99), b.id1(9));
      $display("g=%h %h f=%h", c.g(1), d.g(1), e.f(2));
      $finish(0);
   endrule
endmodule

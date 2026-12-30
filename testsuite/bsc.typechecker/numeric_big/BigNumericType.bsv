package BigNumericType;

// Numeric types on both sides of 2^60, written as literals and computed
// by type functions.  Each number is one type: a computed type meets the
// literal one, and no large number is taken for a small one.

typedef struct { Bit#(8) x; } Tag#(numeric type n) deriving (Bits, Eq, FShow);

function Tag#(n) mk(Bit#(8) v) = Tag { x: v };
function String tagVal(Tag#(n) t) = integerToString(valueOf(n));

typedef 0 Z;
typedef 1152921504606846975 A;                 // 2^60 - 1
typedef TSub#(TExp#(60), 1) A2;
typedef 1152921504606846976 B;                 // 2^60
typedef TMul#(TExp#(30), TExp#(30)) B2;
typedef TDiv#(TExp#(100), TExp#(40)) B3;
typedef TAdd#(B, 1) C;
typedef TExp#(61) G;
typedef TExp#(63) D;
typedef TExp#(64) E;
typedef TExp#(100) F;
typedef TLog#(TAdd#(TExp#(60), 1)) L61;

(* synthesize *)
module sysBigNumericType(Empty);
   Tag#(Z) z = mk(0);  Tag#(TSub#(E, E)) z2 = z;
   Tag#(A) a = mk(1);  Tag#(A2) a2 = a;
   Tag#(B) b = mk(2);  Tag#(B2) b2 = b;  Tag#(B3) b3 = b;
   Tag#(C) c = mk(3);
   Tag#(G) g = mk(8);  Tag#(TMul#(2, B)) g2 = g;
   Tag#(D) d = mk(4);  Tag#(TMul#(2, TExp#(62))) d2 = d;
   Tag#(E) e = mk(5);
   Tag#(F) f = mk(6);
   Reg#(Tag#(B)) rb <- mkReg(b2);
   Reg#(Tag#(E)) re <- mkReg(e);
   Reg#(Tag#(TAdd#(F, B))) rf <- mkReg(mk(7));
   Reg#(Bool) done <- mkReg(False);

   rule r (!done);
      $display("Z %s Z2 %s", tagVal(z), tagVal(z2));
      $display("A %s A2 %s", tagVal(a), tagVal(a2));
      $display("B %s B2 %s B3 %s", tagVal(b), tagVal(b2), tagVal(b3));
      $display("C %s G %s G2 %s", tagVal(c), tagVal(g), tagVal(g2));
      $display("D %s D2 %s", tagVal(d), tagVal(d2));
      $display("E %s F %s", tagVal(e), tagVal(f));
      $display("F+B %s L61 %0d", tagVal(rf), valueOf(L61));
      $display(fshow(rb), " ", fshow(re), " ", fshow(z == z2), fshow(a == a2),
               fshow(b == b3), fshow(g == g2), fshow(d == d2));
      rb <= rb; re <= re; done <= True;
      $finish(0);
   endrule
endmodule

endpackage

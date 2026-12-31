import Vector::*;

// Selection from a vector whose elements are Actions, ActionValues or
// functions, after an update at a dynamic index.  The vectors have 4
// elements and the indexes u and s have 3 bits, so both can be out of range.
// The value of a selection out of range is unspecified, so the counter stops
// before such a selection has an effect.

(* synthesize *)
module sysDynamicSelectFunctions (Empty);
   Reg#(Bit#(8)) r1 <- mkReg(0);
   Reg#(Bit#(8)) r2 <- mkReg(0);
   Reg#(Bit#(8)) r3 <- mkReg(0);
   Reg#(Bit#(8)) c  <- mkReg(0);

   function Bit#(8) plus(Bit#(8) k, Bit#(8) x) = x + k;
   function Action nothing(Bit#(8) x) = noAction;

   rule go;
      Bit#(3) u = c[2:0];
      Bit#(3) s = c[5:3];

      Vector#(4, Action) as = replicate(noAction);
      as[u] = r1._write(c);
      as[s];

      Vector#(4, ActionValue#(Bit#(8))) avs =
          replicate(actionvalue return 3; endactionvalue);
      avs[u] = actionvalue r2 <= c; return 5; endactionvalue;
      let v <- avs[s];

      Vector#(4, function Action g(Bit#(8) x)) gs = replicate(nothing);
      gs[u] = r3._write;
      gs[s](c);

      Vector#(4, function Bit#(8) f(Bit#(8) x)) fs = genWith(compose(plus, fromInteger));
      // before the update
      let f0 = fs[s](c);
      fs[u] = plus(100);
      // a dynamic index, an index that is always in range, and a constant
      let f1 = fs[s](c);
      let f2 = fs[s[1:0]](c);
      let f3 = fs[2](c);

      c <= c + 1;
      $display("%d u=%d s=%d v=%d f=%d,%d,%d,%d r=%d,%d,%d",
               c, u, s, v, f0, f1, f2, f3, r1, r2, r3);
      if (c == 31) $finish(0);
   endrule
endmodule

// An all-ones literal of symbolic width inside a named value.  The names of
// the signals are also names in the C++ that Bluesim generates.
interface NegNameIfc#(numeric type w);
   method Action poke();
   method Bit#(w) get();
endinterface

(* synthesize *)
module mkNegName(NegNameIfc#(w));
   PulseWire pw <- mkPulseWire;
   Reg#(Bit#(w)) r <- mkReg(0);
   Wire#(Bit#(w)) dw <- mkDWire('1);
   rule flip;
      r <= ~r;
   endrule
   method Action poke();
      pw.send;
      dw <= r;
   endmethod
   method get = dw ^ r ^ (pw ? '1 : 0);
endmodule

(* synthesize *)
module sysNegNameBSV(Empty);
   NegNameIfc#(8) a <- mkNegName;
   NegNameIfc#(70) b <- mkNegName;
   Reg#(Bit#(2)) n <- mkReg(0);
   rule poke (n[0] == 1);
      a.poke;
      b.poke;
   endrule
   rule show;
      $display("%d %h %h", n, a.get, b.get);
      n <= n + 1;
      if (n == 3) $finish(0);
   endrule
endmodule

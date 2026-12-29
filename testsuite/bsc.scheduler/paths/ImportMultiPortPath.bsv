// An imported method with two ports and two arguments, of which only the
// second has a combinational path to the result.  The path is tracked for
// each call: g and h report it for their own argument, k (whose path
// argument is a constant) reports none, and chain uses two ports without a
// false cycle.  The argument of the one-port method s also has a path to
// the result of f; that path reaches every call of f.

interface ImportMultiPort#(type t);
   method Bit#(4) f(t a, Bit#(4) b);
   method Bit#(4) s(Bit#(4) c);
endinterface

import "BVI" ImportMultiPortMod =
module mkImportMultiPort(ImportMultiPort#(t)) provisos (Bits#(t, st));
   default_clock no_clock;
   default_reset no_reset;
   method OUT f[2](A, B);
   method OUT2 s(C);
   schedule (f, s) CF (f, s);
   path(B, OUT);
   path(C, OUT);
endmodule

interface ImportMultiPortPathIfc;
   method Bit#(4) g(Bit#(4) x);
   method Bit#(4) h(Bit#(4) x);
   method Bit#(4) k(Bit#(3) y, Bit#(4) x);
   method Bit#(4) chain(Bit#(4) x);
   method Bit#(4) r(Bit#(4) x);
   method Bit#(4) t(Bit#(4) x);
endinterface

(* synthesize *)
module mkImportMultiPortPath(ImportMultiPortPathIfc);
   ImportMultiPort#(Bit#(0)) m <- mkImportMultiPort;
   ImportMultiPort#(Bit#(3)) n <- mkImportMultiPort;
   ImportMultiPort#(Bit#(3)) o <- mkImportMultiPort;
   ImportMultiPort#(Bit#(3)) p <- mkImportMultiPort;
   ImportMultiPort#(Bit#(3)) q <- mkImportMultiPort;

   method g(x) = m.f(0, x);
   method h(x) = n.f(0, x);
   method k(y, x) = o.f(y, 5);
   method chain(x) = p.f(0, p.f(1, x));
   method r(x) = q.f(0, x);
   method t(x) = q.s(x);
endmodule

package SymVecIndexPkg;

// Select and update functions whose index width is a type parameter, and a
// module with a size parameter that uses them.  SymVecIndexImportBSV imports
// this package, so the functions and the module come from its compiled form.

import Vector::*;

function t pkgSel(Vector#(n, t) v, Bit#(w) i) = v[i];

function Vector#(n, t) pkgUpd(Vector#(n, t) v, Bit#(w) i, t x);
   Vector#(n, t) r = v;
   r[i] = x;
   return r;
endfunction

interface PkgVecIfc#(numeric type w);
   method Action wr(Bit#(w) i, Bit#(8) x);
   method Bit#(8) rd(Bit#(w) i);
endinterface

(* synthesize *)
module mkPkgVec(PkgVecIfc#(w));
   Reg#(Vector#(5, Bit#(8))) rv <- mkReg(unpack(40'hE4D3C2B1A0));

   method Action wr(Bit#(w) i, Bit#(8) x);
      rv <= pkgUpd(rv, i, x);
   endmethod

   method Bit#(8) rd(Bit#(w) i) = pkgSel(rv, i);
endmodule

endpackage

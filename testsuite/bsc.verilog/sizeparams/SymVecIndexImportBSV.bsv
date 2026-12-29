// Dynamic select and update with an index of symbolic width through
// functions and a module of another package (SymVecIndexPkg).

import Vector::*;
import SymVecIndexPkg::*;

interface ImpVecIfc#(numeric type w);
   method Bit#(8) updSel(Bit#(w) u, Bit#(8) x, Bit#(w) s);
endinterface

(* synthesize *)
module mkImpVec(ImpVecIfc#(w));
   Vector#(5, Bit#(8)) v = unpack(40'hE4D3C2B1A0);

   method Bit#(8) updSel(Bit#(w) u, Bit#(8) x, Bit#(w) s) =
      pkgSel(pkgUpd(v, u, x), s);
endmodule

(* synthesize *)
module sysSymVecIndexImportBSV(Empty);
   PkgVecIfc#(2) p2 <- mkPkgVec;
   PkgVecIfc#(4) p4 <- mkPkgVec;
   ImpVecIfc#(1) i1 <- mkImpVec;
   ImpVecIfc#(3) i3 <- mkImpVec;

   Reg#(Bit#(5)) step <- mkReg(0);

   rule count;
      step <= step + 1;
      if (step == 15) $finish(0);
   endrule

   // Steps 0 to 7 write at index 0 to 7: p2 has indexes 0 to 3 (the index
   // wraps), and the writes of p4 at 5, 6 and 7 are out of range and change
   // nothing.
   rule write (step < 8);
      p2.wr(step[1:0], { 4'h5, step[3:0] });
      p4.wr(step[3:0], { 4'h6, step[3:0] });
   endrule

   // Steps 8 to 12 read index 0 to 4.
   rule read (step >= 8 && step < 13);
      Bit#(3) i = step[2:0];
      $display("%d p2[%d]=%02h p4[%d]=%02h", step, i[1:0], p2.rd(i[1:0]), i, p4.rd(zeroExtend(i)));
   endrule

   // Every select here is in range.
   rule func;
      Bit#(3) u3 = (step[2:0] > 4) ? 4 : step[2:0];
      Bit#(3) s3 = (step[3:1] > 4) ? 2 : step[3:1];
      $display("%d i1=%02h i3=%02h", step,
               i1.updSel(step[0], 8'h77, step[1]), i3.updSel(u3, 8'h77, s3));
   endrule
endmodule

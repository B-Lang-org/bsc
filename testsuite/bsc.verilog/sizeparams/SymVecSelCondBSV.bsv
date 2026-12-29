// SymVecSelCondBSV: dynamic selection from a Vector whose elements read a method with an
// explicit condition, in plain use and under impCondOf.
//
// The module under test has a numeric size parameter and is synthesized.
// The expected output is the output of this source compiled with
// -D NOSYNTH, which elaborates the module at each fixed size instead.
`define IMP
`define PLAIN
import Vector::*;

interface GIfc;
   method Bit#(8) get();
   method Action arm();
endinterface

(* synthesize *)
module mkSymVecSelCondBSVG(GIfc);
   Reg#(Bool) ok <- mkReg(False);
   method Bit#(8) get() if (ok) = 8'h30;
   method Action arm(); ok <= True; endmethod
endmodule

interface SymVecSelCondBSVIfc#(numeric type n);
   method Action arm();
`ifdef IMP
   method Bool ic(Bit#(4) idx);
`endif
`ifdef PLAIN
   method Bit#(8) sel(Bit#(4) idx);
`endif
`ifdef ONE
   method Bit#(8) selOne(Bit#(4) idx);
`endif
endinterface

// FIXED gives the fixed-size synthesized form of the same module.
`ifdef FIXED
`define NN 3
(* synthesize *)
module mkSymVecSelCondBSV(SymVecSelCondBSVIfc#(3));
`else
`define NN n
`ifndef NOSYNTH
(* synthesize *)
`endif
module mkSymVecSelCondBSV(SymVecSelCondBSVIfc#(n)) provisos (Add#(1, _n, n));
`endif
   GIfc g <- mkSymVecSelCondBSVG;
   function Bit#(8) el(Integer i) = g.get + fromInteger(i);
   Vector#(`NN, Bit#(8)) zs = genWith(el);
   function Bit#(8) elOne(Integer i) = (i == 1) ? g.get : fromInteger(i);
   Vector#(`NN, Bit#(8)) os = genWith(elOne);
   method Action arm() = g.arm;
`ifdef IMP
   method Bool ic(Bit#(4) idx) = impCondOf(zs[idx]);
`endif
`ifdef PLAIN
   method Bit#(8) sel(Bit#(4) idx) = zs[idx];
`endif
`ifdef ONE
   method Bit#(8) selOne(Bit#(4) idx) = os[idx];
`endif
endmodule

(* synthesize *)
module sysSymVecSelCondBSV();
   SymVecSelCondBSVIfc#(3) d <- mkSymVecSelCondBSV;
   Reg#(Bit#(4)) c <- mkReg(0);
   rule cnt; c <= c + 1; if (c == 5) $finish(0); endrule
   rule doArm (c == 2); d.arm; endrule
`ifdef IMP
   rule showI; $display("c=%0d ic=%b", c, d.ic(1)); endrule
`endif
`ifdef PLAIN
   rule showP; $display("c=%0d sel=%h", c, d.sel(2)); endrule
`endif
`ifdef ONE
   rule showO; $display("c=%0d selOne=%h", c, d.selOne(c[0] == 1 ? 1 : 2)); endrule
`endif
endmodule

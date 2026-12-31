// What the solver may conclude about values of symbolic width.  Each module
// is compiled alone (with -g), under Yices and under STP.

import Vector::*;

interface SatPeekIfc#(numeric type w);
   method Bit#(w) width;
   method Bit#(8) peek;
endinterface

// Two unspecified values are independent.  The condition of the rule holds
// when u1 is 0 and the low bits of u2 are 2, so the rule can fire and the
// compiler must not say otherwise.
module mkTwoUnspec(SatPeekIfc#(w))
   provisos (Add#(2, _w, w));
   Reg#(Bit#(8)) r <- mkReg(0);
   Bit#(w) u1 = ?;
   Bit#(w) u2 = ?;
   Bit#(TAdd#(2, w)) e1 = {2'd0, u1};
   Bit#(TAdd#(3, w)) e2 = {3'd0, u2};
   Bit#(2) lo = e2[1:0];
   Bit#(2) cl = (e1 <= 1) ? lo : 2'd3;
   rule r1 (cl == 2);
      r <= r + 1;
   endrule
   method width = 0;
   method peek = r;
endmodule

// The same condition on one value: it is 0, 1 or 3 and never 2, so the
// compiler reports that the rule can never fire.
module mkOneValue(SatPeekIfc#(w))
   provisos (Add#(2, _w, w));
   Reg#(Bit#(8)) r <- mkReg(0);
   Reg#(Bit#(w)) ru <- mkRegU;
   Bit#(TAdd#(2, w)) e1 = {2'd0, ru};
   Bit#(TAdd#(3, w)) e2 = {3'd0, ru};
   Bit#(2) lo = e2[1:0];
   Bit#(2) cl = (e1 <= 1) ? lo : 2'd3;
   rule r1 (cl == 2);
      r <= r + 1;
   endrule
   method width = ru;
   method peek = r;
endmodule

interface WrEqIfc#(numeric type w);
   method Action setIdx(Bit#(w) i, Bit#(w) j);
   method Bit#(32) dumpAll;
endinterface

// Two rules write at indexes that may be equal: when both fire, one write
// replaces the other, and the compiler reports it (G0117).
module mkWrMaybeEq(WrEqIfc#(w))
   provisos (Add#(2, _w, w));
   Vector#(4, Reg#(Bit#(8))) regs <- replicateM(mkReg(8'h10));
   Reg#(Bit#(w)) ri <- mkReg(0);
   Reg#(Bit#(w)) rj <- mkReg(1);
   rule wrI;
      regs[ri] <= 8'hA1;
   endrule
   rule wrJ;
      regs[rj] <= 8'hB2;
   endrule
   method Action setIdx(Bit#(w) i, Bit#(w) j);
      ri <= i;
      rj <= j;
   endmethod
   method Bit#(32) dumpAll = { regs[3], regs[2], regs[1], regs[0] };
endmodule

// With the test that the indexes differ, no register is written by both
// rules, and there is no report.
module mkWrNotEq(WrEqIfc#(w))
   provisos (Add#(2, _w, w));
   Vector#(4, Reg#(Bit#(8))) regs <- replicateM(mkReg(8'h10));
   Reg#(Bit#(w)) ri <- mkReg(0);
   Reg#(Bit#(w)) rj <- mkReg(1);
   rule wrI (ri != rj);
      regs[ri] <= 8'hA1;
   endrule
   rule wrJ (ri != rj);
      regs[rj] <= 8'hB2;
   endrule
   method Action setIdx(Bit#(w) i, Bit#(w) j);
      ri <= i;
      rj <= j;
   endmethod
   method Bit#(32) dumpAll = { regs[3], regs[2], regs[1], regs[0] };
endmodule

// One action writes at two indexes that may be equal: an error (G0004).
module mkWrOneAction(WrEqIfc#(w))
   provisos (Add#(2, _w, w));
   Vector#(4, Reg#(Bit#(8))) regs <- replicateM(mkReg(8'h10));
   method Action setIdx(Bit#(w) i, Bit#(w) j);
      regs[i] <= 8'hA1;
      regs[j] <= 8'hB2;
   endmethod
   method Bit#(32) dumpAll = { regs[3], regs[2], regs[1], regs[0] };
endmodule

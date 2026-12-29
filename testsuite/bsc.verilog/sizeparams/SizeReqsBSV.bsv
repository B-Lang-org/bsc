// Size-parameterized modules with size requirements, instantiated at sizes
// that satisfy the requirements.

// w = 0 is a valid size when no signal has the width w
interface IfcInc#(numeric type w);
   method Bit#(TAdd#(w, 1)) inc(Bit#(TAdd#(w, 1)) x);
   method Bit#(TAdd#(w, 1)) width;
endinterface

(* synthesize *)
module mkReqInc(IfcInc#(w));
   method inc(x) = x + 1;
   method width = fromInteger(valueOf(w));
endmodule

// two literals that are the same value at width 1: the first match wins
interface IfcPick#(numeric type w);
   method Bit#(4) pick(Bit#(w) x);
endinterface

(* synthesize *)
module mkReqPick(IfcPick#(w));
   method Bit#(4) pick(Bit#(w) x);
      if (x == 1) return 1;
      else if (x == -1) return 2;
      else return 3;
   endmethod
endmodule

// a shift by a literal whose width is the size parameter: the count is
// the literal modulo 2^w
interface IfcShift#(numeric type w);
   method Bit#(8) shl(Bit#(8) x);
   method Bit#(8) shr(Bit#(8) x);
endinterface

(* synthesize *)
module mkReqShift(IfcShift#(w));
   method Bit#(8) shl(Bit#(8) x);
      Bit#(w) k = 2;
      return x << k;
   endmethod
   method Bit#(8) shr(Bit#(8) x);
      Bit#(w) k = 2;
      return x >> k;
   endmethod
endmodule

// a requirement of a child (TLog#(n) >= 1) holds for every instance of
// the parent, and msb requires v >= 1
interface IfcPtr#(numeric type n);
   method Bool same(Bit#(TLog#(n)) x, Bit#(TLog#(n)) y);
endinterface

(* synthesize *)
module mkReqPtr(IfcPtr#(n));
   method same(x, y) = (x == y);
endmodule

interface IfcMid#(numeric type v);
   method Bool same(Bit#(TLog#(TAdd#(v, 15))) x, Bit#(TLog#(TAdd#(v, 15))) y);
   method Bit#(1) top(Bit#(v) x);
endinterface

(* synthesize *)
module mkReqMid(IfcMid#(v));
   IfcPtr#(TAdd#(v, 15)) p <- mkReqPtr;
   method same(x, y) = p.same(x, y);
   method top(x) = msb(x);
endmodule

// a negative literal and selects at constant indices (these require w >= 4)
interface IfcSel#(numeric type w);
   method Bit#(w) addNeg(Bit#(w) x);
   method Bit#(4) low(Bit#(w) x);
   method Bit#(1) bit3(Bit#(w) x);
endinterface

(* synthesize *)
module mkReqSel(IfcSel#(w));
   method addNeg(x) = x + (-3);
   method low(x) = x[3:0];
   method bit3(x) = x[3];
endmodule

(* synthesize *)
module sysSizeReqsBSV(Empty);
   IfcInc#(0) inc0 <- mkReqInc;
   IfcInc#(3) inc3 <- mkReqInc;
   IfcPick#(1) pick1 <- mkReqPick;
   IfcPick#(2) pick2 <- mkReqPick;
   IfcPick#(4) pick4 <- mkReqPick;
   IfcShift#(1) sh1 <- mkReqShift;
   IfcShift#(2) sh2 <- mkReqShift;
   IfcShift#(4) sh4 <- mkReqShift;
   IfcMid#(1) mid1 <- mkReqMid;
   IfcMid#(5) mid5 <- mkReqMid;
   IfcSel#(4) sel4 <- mkReqSel;
   IfcSel#(9) sel9 <- mkReqSel;
   Reg#(Bit#(5)) c <- mkReg(0);
   rule r;
      c <= c + 1;
      $display("c=%0d inc: w0=%0d w3=%0d width: w0=%0d w3=%0d", c,
               inc0.inc(truncate(c)), inc3.inc(truncate(c)), inc0.width, inc3.width);
      $display("  pick: w1=%0d w2=%0d w4=%0d",
               pick1.pick(truncate(c)), pick2.pick(truncate(c)), pick4.pick(truncate(c)));
      $display("  shift at w=1: shl=%0d shr=%0d",
               sh1.shl(zeroExtend(c)), sh1.shr(8'h80 | zeroExtend(c)));
      $display("  shl: w2=%0d w4=%0d shr: w2=%0d w4=%0d",
               sh2.shl(zeroExtend(c)), sh4.shl(zeroExtend(c)),
               sh2.shr(8'h80 | zeroExtend(c)), sh4.shr(8'h80 | zeroExtend(c)));
      $display("  mid: same1=%b same5=%b top1=%b top5=%b",
               mid1.same(3, truncate(c)), mid5.same(3, c),
               mid1.top(truncate(c)), mid5.top(c));
      $display("  sel: neg4=%0d neg9=%0d low4=%0d low9=%0d bit4=%b bit9=%b",
               sel4.addNeg(truncate(c)), sel9.addNeg(zeroExtend(c)),
               sel4.low(truncate(c)), sel9.low(zeroExtend(c)),
               sel4.bit3(truncate(c)), sel9.bit3(zeroExtend(c)));
      if (c == 17) $finish(0);
   endrule
endmodule

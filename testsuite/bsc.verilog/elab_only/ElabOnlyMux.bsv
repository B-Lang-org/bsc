interface EMuxLut;
   method Bit#(8) lookup(Bit#(8) x);
endinterface

(* synthesize *)
module mkEMuxLut(EMuxLut);
   Reg#(Bit#(8)) mask <- mkReg(8'h5a);
   method Bit#(8) lookup(Bit#(8) x);
      return x ^ mask;
   endmethod
endmodule

interface EMuxSink;
   method Action put(Bit#(8) x);
   method Bit#(8) peek();
endinterface

// The method only writes a register, so put SBR put: two callers may
// fire in the same cycle and the later one in the execution order wins.
(* synthesize *)
module mkESink(EMuxSink);
   Reg#(Bit#(8)) s <- mkReg(0);
   method Action put(Bit#(8) x);
      s <= x;
   endmethod
   method Bit#(8) peek() = s;
endmodule

interface EMuxAcc;
   method Action add(Bit#(8) x);
   method Bit#(8) total();
endinterface

// The method reads and writes the same register, so add C add: the
// scheduler lets only one caller fire in a cycle.
(* synthesize *)
module mkEAcc(EMuxAcc);
   Reg#(Bit#(8)) s <- mkReg(0);
   method Action add(Bit#(8) x);
      s <= s + x;
   endmethod
   method Bit#(8) total() = s;
endmodule

interface EMuxTop;
   method Action driveA(Bit#(8) x);
   method Action driveB(Bit#(8) y);
   method Action driveC(Bit#(8) z);
   method Bit#(8) result();
endinterface

// Exercises multi-caller argument muxing from a .ba file across:
//   * lut.lookup: callers with disjoint conditions sharing the one port
//     of a value method (parallel mux)
//   * acc.add: callers whose conditions overlap but which conflict, so
//     the scheduler makes them exclusive (parallel mux)
//   * sink.put: callers which may fire together on a submodule method
//     that is SBR with itself (priority mux)
//   * cr._write: callers which may fire together on a register
//     (priority mux, the last rule in the execution order first; the
//     first and the last rule write the same value, and their arms must
//     stay apart because the middle rule comes between them)
(* synthesize *)
module mkEMuxTop(EMuxTop);
   Reg#(Bit#(8)) cr <- mkReg(0);
   Reg#(Bit#(8)) lv <- mkReg(0);
   EMuxLut lut <- mkEMuxLut;
   EMuxSink sink <- mkESink;
   EMuxAcc acc <- mkEAcc;

   Wire#(Bit#(8)) reqA <- mkDWire(0);
   Wire#(Bit#(8)) reqB <- mkDWire(0);
   Wire#(Bit#(8)) reqC <- mkDWire(0);
   Reg#(Bool) enA <- mkReg(False);
   Reg#(Bool) enB <- mkReg(False);
   Reg#(Bool) enC <- mkReg(False);

   rule lut_from_a (enA && !enB && !enC);
      lv <= lut.lookup(reqA);
   endrule

   rule lut_from_b (enB && !enC);
      lv <= lut.lookup(reqB);
   endrule

   rule lut_from_c (enC);
      lv <= lut.lookup(reqC);
   endrule

   rule acc_from_a (enA);
      acc.add(reqA + 5);
   endrule

   rule acc_from_b (enB);
      acc.add(reqB + 6);
   endrule

   rule acc_from_c (enC);
      acc.add(reqC + 7);
   endrule

   (* execution_order = "sink_from_a, sink_from_b" *)
   rule sink_from_a (enA);
      sink.put(reqA + 3);
   endrule

   rule sink_from_b (enB);
      sink.put(reqB + 4);
   endrule

   (* execution_order = "cr_from_a, cr_from_b, cr_from_c" *)
   rule cr_from_a (enA);
      cr <= reqA + 1;
   endrule

   rule cr_from_b (enB);
      cr <= reqB + 2;
   endrule

   rule cr_from_c (enC);
      cr <= reqA + 1;
   endrule

   method Action driveA(Bit#(8) x);
      reqA <= x;
      enA <= (x != 0);
   endmethod

   method Action driveB(Bit#(8) y);
      reqB <= y;
      enB <= (y != 0);
   endmethod

   method Action driveC(Bit#(8) z);
      reqC <= z;
      enC <= (z != 0);
   endmethod

   method Bit#(8) result();
      return sink.peek() ^ acc.total() ^ cr ^ lv;
   endmethod
endmodule

interface EMuxShadow;
   method Action start(Bit#(8) a, Bit#(8) b);
   method Bit#(8) value();
endinterface

// The rule fires in every cycle and executes after the always enabled
// method (it reads the wire which the method writes), so in the priority
// mux for val._write the rule's arm comes first with a constant selector:
// the method's arm is dropped and its argument "a" is unused.
(* synthesize, always_enabled = "start" *)
module mkEMuxShadow(EMuxShadow);
   Reg#(Bit#(8)) val <- mkReg(0);
   RWire#(Bit#(8)) seen <- mkRWire;

   rule overwrite;
      val <= fromMaybe(8'h7f, seen.wget) ^ 8'h55;
   endrule

   method Action start(Bit#(8) a, Bit#(8) b);
      val <= a;
      seen.wset(b);
   endmethod

   method Bit#(8) value() = val;
endmodule

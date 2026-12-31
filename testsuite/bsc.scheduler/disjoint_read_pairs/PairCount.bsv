// Which pairs of rules the scheduler tests for disjointness.
// -trace-smt-test prints "comparing rules" once for each tested pair.

// The rules share no instance: no step reads the verdict of the pair.
(* synthesize *)
module sysCountNone#(parameter Bit#(2) cfg)(Empty);
   Reg#(Bit#(8)) p <- mkReg(0);
   Reg#(Bit#(8)) q <- mkReg(0);
   rule a (cfg[0] == 1); p <= p + 1; endrule
   rule b (cfg[1] == 1); q <= q + 1; endrule
endmodule

// The rules only read one register: the verdict of the pair is stored
// in a .ba file and has no other reader.
(* synthesize *)
module sysCountShare(Empty);
   Reg#(Bit#(2)) sel <- mkReg(0);
   Reg#(Bit#(8)) p <- mkReg(0);
   Reg#(Bit#(8)) q <- mkReg(0);
   rule a (sel == 0); p <= p + 1; endrule
   rule b (sel == 1); q <= q + 1; endrule
endmodule

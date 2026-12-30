package WireTypeMapPorts;

import FIFOF::*;

// Ports whose names differ from the default spelling: renamed ready and
// enable ports, sub-interfaces with a prefix and with an empty one,
// ports that the pragmas remove (always_enabled, always_ready), an
// imported module with several copies of a method, and a concurrent
// register.

interface PortsSub;
   method Action put(Bit#(4) x);
   method Bit#(4) get();
endinterface

interface PortsLeaf;
   (* always_enabled *)
   method Action tick();
   (* always_ready *)
   method Bit#(8) count();
   (* ready = "pushOK", enable = "go", prefix = "" *)
   method Action push((* port = "dat" *) Bit#(4) x);
   (* ready = "peekOK", result = "peekVal" *)
   method Bit#(4) peek();
   method ActionValue#(Bit#(4)) pop();
   (* prefix = "P" *)
   interface PortsSub pre;
   (* prefix = "" *)
   interface PortsSub flat;
endinterface

(* synthesize *)
module mkPortsLeaf(PortsLeaf);
   Reg#(Bit#(8))   ticks <- mkReg(0);
   FIFOF#(Bit#(4)) q     <- mkFIFOF;
   Reg#(Bit#(4))   r     <- mkReg(0);
   Reg#(Bit#(4))   s     <- mkReg(0);

   method Action tick(); ticks <= ticks + 1; endmethod
   method count = ticks;
   method Action push(Bit#(4) x); q.enq(x); endmethod
   method peek = q.first;
   method ActionValue#(Bit#(4)) pop(); q.deq; return q.first; endmethod
   interface PortsSub pre;
      method Action put(Bit#(4) x) if (r != 15); r <= x; endmethod
      method get = r;
   endinterface
   interface PortsSub flat;
      method Action put(Bit#(4) x) if (s != 15); s <= x; endmethod
      method get = s;
   endinterface
endmodule

interface PortsMulti;
   method Action wr(Bit#(4) a, Bit#(2) b);
   method Bit#(4) rd(Bit#(2) addr);
endinterface

// Four copies of wr and two of rd: the ports are A_1 to A_4, B_1 to B_4,
// ENABLE_1 to ENABLE_4, ADDR_1, ADDR_2, DOUT_1 and DOUT_2.
import "BVI" PortsMultiVerilog =
module mkPortsMulti (PortsMulti);
   default_clock clk(CLK);
   default_reset rst(RST_N);
   method wr[4](A, B) enable(ENABLE);
   method DOUT rd[2](ADDR);
   schedule wr CF wr;
   schedule rd CF (rd, wr);
endmodule

(* synthesize *)
module mkPortsTop(Empty);
   PortsLeaf     leaf    <- mkPortsLeaf;
   PortsMulti    m       <- mkPortsMulti;
   Reg#(Bit#(4)) creg[2] <- mkCReg(2, 0);
   Reg#(Bit#(8)) acc     <- mkReg(0);

   rule t; leaf.tick; endrule
   rule p; leaf.push(truncate(acc)); endrule
   rule g;
      let v <- leaf.pop;
      acc <= acc + extend(v) + leaf.count + extend(leaf.peek);
   endrule
   rule a; m.wr(creg[0], 1); endrule
   rule b; m.wr(creg[1], 2); endrule
   rule c; creg[0] <= m.rd(0); endrule
   rule d; creg[1] <= m.rd(1) + leaf.pre.get + leaf.flat.get; endrule
   rule e; leaf.pre.put(truncate(acc)); endrule
   rule f; leaf.flat.put(truncate(acc) + 1); endrule
endmodule

endpackage

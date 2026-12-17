import ProbeWire::*;

// A value method (get) and an action method (put) conflict and call one
// submodule method with their own arguments, but their ready conditions
// are disjoint, so the two uses share a port: of a one-port method (look)
// in mkValueMethodDisjointOnePort, and of a method without a port limit
// (the id method of mkProbeWire) in mkValueMethodDisjointNoLimit.  The
// Verilog and Bluesim outputs agree.

interface ValueMethodDisjoint_Look;
   method Bit#(8) look(Bit#(8) x);
endinterface

(* synthesize *)
module mkValueMethodDisjoint_Look(ValueMethodDisjoint_Look);
   Reg#(Bit#(8)) base <- mkReg(100);
   method Bit#(8) look(Bit#(8) x) = base + x;
endmodule

interface ValueMethodDisjoint;
   method Bit#(8) get(Bit#(8) x);
   method Action put(Bit#(8) y);
   method Action start();
endinterface

// get reads a, which put writes (get before put), and get reads w,
// which put writes (put before get): the methods conflict.
(* synthesize *)
module mkValueMethodDisjointOnePort(ValueMethodDisjoint);
   ValueMethodDisjoint_Look c <- mkValueMethodDisjoint_Look;
   Reg#(Bit#(8)) a <- mkReg(0);
   Reg#(Bool) busy <- mkReg(False);
   RWire#(Bit#(8)) w <- mkRWire;

   method Bit#(8) get(Bit#(8) x) if (!busy) = c.look(x) + a + fromMaybe(0, w.wget);
   method Action put(Bit#(8) y) if (busy);
      w.wset(y);
      a <= c.look(y);
      busy <= False;
   endmethod
   method Action start() if (!busy);
      busy <= True;
   endmethod
endmodule

// get and put conflict because both call pw.id.
(* synthesize *)
module mkValueMethodDisjointNoLimit(ValueMethodDisjoint);
   ProbeWire#(Bit#(8)) pw <- mkProbeWire;
   Reg#(Bit#(8)) a <- mkReg(0);
   Reg#(Bool) busy <- mkReg(False);

   method Bit#(8) get(Bit#(8) x) if (!busy) = pw.id(x) + a;
   method Action put(Bit#(8) y) if (busy);
      a <= pw.id(y);
      busy <= False;
   endmethod
   method Action start() if (!busy);
      busy <= True;
   endmethod
endmodule

// In each period of four cycles: get twice, start, put.
(* synthesize *)
module sysValueMethodDisjointReady(Empty);
   ValueMethodDisjoint one <- mkValueMethodDisjointOnePort;
   ValueMethodDisjoint nol <- mkValueMethodDisjointNoLimit;
   Reg#(Bit#(8)) n <- mkReg(0);

   rule count;
      n <= n + 1;
      if (n == 11) $finish(0);
   endrule

   rule get_one (n[1:0] < 2);
      $display("%d: one port get %d", n, one.get(n));
   endrule

   rule start_one (n[1:0] == 2);
      one.start;
   endrule

   rule put_one (n[1:0] == 3);
      one.put(n + 50);
   endrule

   rule get_nol (n[1:0] < 2);
      $display("%d: no limit get %d", n, nol.get(n));
   endrule

   rule start_nol (n[1:0] == 2);
      nol.start;
   endrule

   rule put_nol (n[1:0] == 3);
      nol.put(n + 50);
   endrule
endmodule

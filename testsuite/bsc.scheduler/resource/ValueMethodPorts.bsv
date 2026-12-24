import ProbeWire::*;

// Uses of a one-port method (look) and of a method that conflicts with
// itself and so has no port limit (the id method of mkProbeWire), by the
// value methods, action methods and rules of one module.  resource.exp
// has the result expected for each module.

interface ValueMethodPorts_Look;
   method Bit#(8) look(Bit#(8) x);
endinterface

(* synthesize *)
module mkValueMethodPorts_Look(ValueMethodPorts_Look);
   Reg#(Bit#(8)) base <- mkReg(100);
   method Bit#(8) look(Bit#(8) x) = base + x;
endmodule

interface ValueMethodPorts_TwoGets;
   method Bit#(8) get1(Bit#(8) x);
   method Bit#(8) get2(Bit#(8) y);
endinterface

// Two value methods that do not conflict.  Both uses are live when the
// methods are ready, so no arbitration can separate them.
module sysValueMethodTwoGets(ValueMethodPorts_TwoGets);
   ValueMethodPorts_Look c <- mkValueMethodPorts_Look;

   method Bit#(8) get1(Bit#(8) x) = c.look(x);
   method Bit#(8) get2(Bit#(8) y) = c.look(y);
endmodule

interface ValueMethodPorts_GetPut;
   method Bit#(8) get(Bit#(8) x);
   method Action put(Bit#(8) y);
endinterface

// The use c.look(k) belongs to the value method get and to the rule r.
// Arbitration can block r while put is enabled, but not get.
module sysValueMethodMixedUsers(ValueMethodPorts_GetPut);
   ValueMethodPorts_Look c <- mkValueMethodPorts_Look;
   Reg#(Bit#(8)) k <- mkReg(1);
   Reg#(Bit#(8)) a <- mkReg(0);
   Reg#(Bit#(8)) b <- mkReg(0);

   rule r;
      a <= c.look(k);
   endrule

   method Bit#(8) get(Bit#(8) x) = c.look(k) + x;
   method Action put(Bit#(8) y);
      b <= c.look(y);
   endmethod
endmodule

interface ValueMethodPorts_PutGet;
   method Action put(Bit#(8) y);
   method Bit#(8) get(Bit#(8) x);
endinterface

// As sysValueMethodOnePort, with the action method declared first.
module sysValueMethodActionFirst(ValueMethodPorts_PutGet);
   ValueMethodPorts_Look c <- mkValueMethodPorts_Look;
   Reg#(Bit#(8)) a <- mkReg(0);
   RWire#(Bit#(8)) w <- mkRWire;

   method Action put(Bit#(8) y);
      w.wset(y);
      a <= c.look(y);
   endmethod
   method Bit#(8) get(Bit#(8) x) = c.look(x) + a + fromMaybe(0, w.wget);
endmodule

interface ValueMethodPorts_Get;
   method Bit#(8) get(Bit#(8) x);
endinterface

// A value method and a rule that does not conflict with it.  Arbitration
// blocks the rule while the method is ready.
module sysValueMethodAndRule(ValueMethodPorts_Get);
   ValueMethodPorts_Look c <- mkValueMethodPorts_Look;
   Reg#(Bit#(8)) a <- mkReg(0);
   Reg#(Bit#(8)) k <- mkReg(1);
   Reg#(Bool) ok <- mkReg(False);

   rule r;
      a <= c.look(k);
   endrule

   rule t;
      ok <= !ok;
   endrule

   method Bit#(8) get(Bit#(8) x) if (ok) = c.look(x);
endmodule

// A rule that conflicts with a value method (get must read a before r
// writes it, and w after r writes it) is blocked while the method is
// ready, so the two uses share the port.
module sysValueMethodBlocksRule(ValueMethodPorts_Get);
   ValueMethodPorts_Look c <- mkValueMethodPorts_Look;
   Reg#(Bit#(8)) a <- mkReg(0);
   Reg#(Bit#(8)) k <- mkReg(1);
   Reg#(Bool) ok <- mkReg(False);
   RWire#(Bit#(8)) w <- mkRWire;

   rule r;
      w.wset(k);
      a <= c.look(k);
   endrule

   rule t;
      ok <= !ok;
   endrule

   method Bit#(8) get(Bit#(8) x) if (ok) = c.look(x) + a + fromMaybe(0, w.wget);
endmodule

interface ValueMethodPorts_Select;
   method Bit#(8) get(Bool s, Bit#(8) x, Bit#(8) y);
endinterface

// One value method with two uses under exclusive conditions.
module sysValueMethodNoLimitTwoUses(ValueMethodPorts_Select);
   ProbeWire#(Bit#(8)) pw <- mkProbeWire;

   method Bit#(8) get(Bool s, Bit#(8) x, Bit#(8) y) = s ? pw.id(x) : pw.id(y);
endmodule

// A value method and an action method whose uses have exclusive
// conditions, but whose ready conditions are not disjoint.
module sysValueMethodNoLimitExclusive(ValueMethodPorts_GetPut);
   ProbeWire#(Bit#(8)) pw <- mkProbeWire;
   Reg#(Bool) flag <- mkReg(False);
   Reg#(Bit#(8)) a <- mkReg(0);

   rule t;
      flag <= !flag;
   endrule

   method Bit#(8) get(Bit#(8) x) = flag ? pw.id(x) : 0;
   method Action put(Bit#(8) y) if (!flag);
      a <= pw.id(y);
   endmethod
endmodule

// As sysValueMethodActionFirst, on the method without a port limit.
module sysValueMethodNoLimitActionFirst(ValueMethodPorts_PutGet);
   ProbeWire#(Bit#(8)) pw <- mkProbeWire;
   Reg#(Bit#(8)) a <- mkReg(0);

   method Action put(Bit#(8) y);
      a <= pw.id(y);
   endmethod
   method Bit#(8) get(Bit#(8) x) = pw.id(x) + a;
endmodule

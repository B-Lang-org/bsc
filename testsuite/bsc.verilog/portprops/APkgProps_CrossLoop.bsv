// Two clock-crossing wires which feed each other.  The path analysis
// does not follow paths through clock-crossing wires, so this loop
// reaches the property deduction, which must not follow it forever.

import Clocks::*;

interface CrossLoop_Ifc;
   method Bit#(8) out;
endinterface

(* synthesize *)
module mkAPkgProps_CrossLoop #(Clock clkB) (CrossLoop_Ifc);
   Clock clkA <- exposeCurrentClock;
   Tuple2#(Wire#(Bit#(8)), Maybe#(Name__)) pa <- mkBypassCrossingWire(clkB);
   Tuple2#(Wire#(Bit#(8)), Maybe#(Name__)) pb <-
       mkBypassCrossingWire(clkA, clocked_by clkB, reset_by noReset);
   Wire#(Bit#(8)) wa = tpl_1(pa);
   Wire#(Bit#(8)) wb = tpl_1(pb);

   (* fire_when_enabled, no_implicit_conditions *)
   rule a_from_b;
      wa <= wb;
   endrule

   (* fire_when_enabled, no_implicit_conditions *)
   rule b_from_a;
      wb <= wa;
   endrule

   method out = wb;
endmodule

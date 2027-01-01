// Modules of the library that are imported Verilog with a combinational path
// from an argument to a result.  The path is in the path table of a module
// that uses them.

import Clocks::*;
import ProbeWire::*;
import ZBusUtil::*;

interface Lookup;
   method Action put(Bit#(4) addr, Bit#(8) data);
   method Bit#(8) get(Bit#(4) addr);
endinterface

(* synthesize *)
module mkLibraryPathsRam(Lookup);
   DualPortRamIfc#(Bit#(4), Bit#(8)) ram <- mkDualRam;
   method put = ram.write;
   method get = ram.read;
endmodule

interface Through;
   method Bit#(8) through(Bit#(8) x);
endinterface

(* synthesize *)
module mkLibraryPathsProbe(Through);
   ProbeWire#(Bit#(8)) probe <- mkProbeWire;
   method through = probe.id;
endmodule

interface ThroughZ;
   method Bit#(8) through(Bit#(8) x, Bool enable_x, Bit#(8) y, Bool enable_y);
endinterface

(* synthesize *)
module mkLibraryPathsZ(ThroughZ);
   ConvertToZ#(Bit#(8)) toZ1 <- mkConvertToZ;
   ConvertToZ#(Bit#(8)) toZ2 <- mkConvertToZ;
   ResolveZ#(Bit#(8)) bus <- mkResolveZ;
   ConvertFromZ#(Bit#(8)) fromZ <- mkConvertFromZ;
   method through(x, enable_x, y, enable_y) =
      fromZ.convert(bus.resolve(toZ1.convert(x, enable_x), toZ2.convert(y, enable_y)));
endmodule

(* synthesize *)
module mkLibraryPathsCrossing(Clock clk2, (* port = "x" *) Bit#(8) x,
                              ReadOnly#(Bit#(8)) ifc);
   ReadOnly#(Bit#(8)) crossed <- mkNullCrossing(clk2, x);
   return crossed;
endmodule

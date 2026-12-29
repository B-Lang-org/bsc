// A "path" statement can name every kind of port of an imported module:
// method ports (arguments, enables, results and ready signals), inout
// ports, and clock and reset ports with their gates.

package PathPortKinds;

interface Foo;
   method Action put(Bit#(8) x);
   method Bit#(8) get();
endinterface

import "BVI" Foo =
module mkFoo(Foo);
   default_clock clk(CLK);
   default_reset rst(RST_N);
   method put(D_IN) enable(EN_PUT) ready(RDY_PUT);
   method D_OUT get() ready(RDY_GET);
   path (EN_PUT, RDY_GET);
   path (D_IN, RDY_PUT);
   path (D_IN, D_OUT);
   schedule put C put;
   schedule get CF (get, put);
endmodule

interface FooIO;
   interface Inout#(Bit#(8)) io;
   method Bit#(8) get();
endinterface

import "BVI" FooIO =
module mkFooIO#(Inout#(Bit#(8)) a)(FooIO);
   default_clock clk(CLK);
   default_reset no_reset;
   inout IOA = a;
   ifc_inout io(IO);
   method D_OUT get();
   path (IO, D_OUT);
   path (IOA, D_OUT);
   path (IOA, IO);
   schedule get CF get;
endmodule

interface FooClk;
   interface Clock clk_out;
   interface Reset rst_out;
endinterface

import "BVI" FooClk =
module mkFooClk#(Clock cin)(FooClk);
   default_clock clk(CLK, CLK_GATE);
   default_reset rst(RST_N);
   input_clock cin(CIN, CIN_GATE) = cin;
   output_clock clk_out(CLK_OUT, CLK_GATE_OUT);
   output_reset rst_out(RST_OUT) clocked_by(clk_out);
   path (CIN, CLK_OUT);
   path (CIN_GATE, CLK_GATE_OUT);
   path (CLK_GATE, CLK_GATE_OUT);
   path (RST_N, RST_OUT);
endmodule

endpackage

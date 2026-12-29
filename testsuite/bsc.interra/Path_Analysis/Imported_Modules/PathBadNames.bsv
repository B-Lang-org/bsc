// The port names in a "path" statement are checked against the ports of
// the imported module.  A path runs from one of its input ports to one
// of its output ports.

interface Adder;
   method Bit#(8) sum(Bit#(8) a, Bit#(8) b);
endinterface

// "AA" is not a port
import "BVI" adder8 =
module vAdderBadSource (Adder);
   default_clock clk(CLK);
   default_reset no_reset;
   method SUM sum(A, B);
   schedule sum CF sum;
   path (AA, SUM);
endmodule

// "SUMM" is not a port
import "BVI" adder8 =
module vAdderBadDest (Adder);
   default_clock clk(CLK);
   default_reset no_reset;
   method SUM sum(A, B);
   schedule sum CF sum;
   path (A, SUMM);
endmodule

// a clock port is an input port
import "BVI" adder8 =
module vAdderClock (Adder);
   default_clock clk(CLK);
   default_reset no_reset;
   method SUM sum(A, B);
   schedule sum CF sum;
   path (CLK, SUM);
endmodule

interface Strobe;
   method Bit#(8) out;
   method Action poke;
endinterface

// an enable marked "inhigh" is a placeholder and not a port
import "BVI" strobe8 =
module vStrobeInhigh (Strobe);
   default_clock clk(CLK);
   default_reset no_reset;
   method OUT out;
   method poke() enable((*inhigh*) EN);
   schedule out CF out;
   schedule poke C poke;
   schedule out SB poke;
   path (EN, OUT);
endmodule

// a parameter of the module is not a port
import "BVI" strobe8 =
module vStrobeParam #(parameter Bit#(8) p) (Strobe);
   default_clock clk(CLK);
   default_reset no_reset;
   parameter P = p;
   method OUT out;
   method poke() enable(EN);
   schedule out CF out;
   schedule poke C poke;
   schedule out SB poke;
   path (P, OUT);
endmodule

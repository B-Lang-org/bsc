package RoundTripForms;

// More constructs for the format 2 round trip (frontend.exp): a type
// that is exported without its fields, a type parameter with a kind
// annotation, a value that is left undetermined, and an imported Verilog
// module whose schedule has pairs of several classes

export Slot;
export emptySlot;
export slotCount;
export RoundTripPrim(..);
export mkRoundTripPrim;

typedef struct {
   UInt#(n) count;
   t        item;
} Slot#(numeric type n, type t) deriving (Bits, Eq);

function Slot#(n, t) emptySlot();
   return Slot { count: 0, item: ? };
endfunction

function UInt#(n) slotCount(Slot#(n, t) s);
   return s.count;
endfunction

interface RoundTripPrim;
   method Action put(Bit#(8) d);
   method Bit#(8) get();
   method Action clear();
endinterface

import "BVI" RoundTripPrim =
module mkRoundTripPrim(RoundTripPrim);
   default_clock clk(CLK);
   default_reset rst(RST);
   method put(D) enable(EN_PUT);
   method Q get();
   method clear() enable(EN_CLR);
   schedule get CF get;
   schedule get SB (put, clear);
   schedule put C put;
   schedule clear SBR put;
   schedule clear C clear;
endmodule

endpackage

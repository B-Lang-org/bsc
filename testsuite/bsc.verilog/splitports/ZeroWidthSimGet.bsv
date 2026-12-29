// Regression test for Bluetcl `sim get` on <= 64-bit WideData (ATTuple)
// Bluesim method ports (both single-real-field + Bit#(0) and multi-real-field).

import SplitPorts::*;

typedef struct {
   Bit#(0) tag;
   Bit#(8) data;
} Rsp deriving (Bits);

typedef struct {
   Bit#(4) a;
   Bit#(8) b;
} Two deriving (Bits);

interface SimGetIfc;
   method ShallowSplit#(Rsp) get;
   method ActionValue#(ShallowSplit#(Rsp)) take;
   method ShallowSplit#(Two) getTwo;
endinterface

(* synthesize *)
module mkZeroWidthSimGetDut(SimGetIfc);
   Reg#(Bit#(8)) r <- mkReg(8'h5a);

   method ShallowSplit#(Rsp) get =
      tagged ShallowSplit (Rsp { tag: 0, data: r });

   method ActionValue#(ShallowSplit#(Rsp)) take;
      r <= r + 1;
      return tagged ShallowSplit (Rsp { tag: 0, data: r ^ 8'hff });
   endmethod

   method ShallowSplit#(Two) getTwo =
      tagged ShallowSplit (Two { a: 4'h3, b: 8'h5a });
endmodule

(* synthesize *)
module sysZeroWidthSimGet();
   SimGetIfc d <- mkZeroWidthSimGetDut;
   rule go;
      let g  = unShallowSplit(d.get);
      let t <- d.take;
      let tw = unShallowSplit(d.getTwo);
      $display("g=%02h t=%02h tw=%01h_%02h", g.data, unShallowSplit(t).data, tw.a, tw.b);
   endrule
endmodule

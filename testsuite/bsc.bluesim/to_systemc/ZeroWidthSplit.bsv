import SplitPorts::*;

typedef struct {
   Bit#(0) addr;
   Bit#(8) data;
} AddrData deriving (Bits, Eq);

typedef struct {
   Bit#(0) addr;
   Bool    flag;
} AddrFlag deriving (Bits, Eq);

typedef struct {
   Bit#(8) a;
   Bit#(8) b;
} TwoFields deriving (Bits, Eq);

interface ScSplitIfc;
   (* always_ready *)
   method ShallowSplit#(AddrData) getAddrData;
   (* always_ready *)
   method ShallowSplit#(AddrFlag) getAddrFlag;
   (* always_ready, always_enabled *)
   method Action putAddrData(ShallowSplit#(AddrData) req);
   (* always_ready *)
   method ActionValue#(ShallowSplit#(AddrData)) avAddrData;
endinterface

(* synthesize *)
(* enabled_when_ready = "avAddrData" *)
module mkScSplit(ScSplitIfc);
   Reg#(Bit#(8)) r <- mkReg(8'h42);
   Reg#(Bool)    f <- mkReg(True);

   method ShallowSplit#(AddrData) getAddrData =
      tagged ShallowSplit (AddrData { addr: 0, data: r });

   method ShallowSplit#(AddrFlag) getAddrFlag =
      tagged ShallowSplit (AddrFlag { addr: 0, flag: f });

   method Action putAddrData(ShallowSplit#(AddrData) req);
      r <= (unShallowSplit(req)).data;
      f <= !f;
   endmethod

   method ActionValue#(ShallowSplit#(AddrData)) avAddrData;
      return tagged ShallowSplit (AddrData { addr: 0, data: r + 8'h10 });
   endmethod
endmodule

interface ScMultiSplitIfc;
   (* always_ready *)
   method ShallowSplit#(TwoFields) getTwo;
endinterface

(* synthesize *)
module mkScMultiSplit(ScMultiSplitIfc);
   Reg#(TwoFields) r <- mkReg(TwoFields { a: 8'h11, b: 8'h22 });
   method ShallowSplit#(TwoFields) getTwo = tagged ShallowSplit r;
endmodule

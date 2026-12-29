import SplitPorts::*;

typedef struct {
   Bit#(0) addr;
   Bit#(8) data;
} AddrData deriving (Bits, Eq);

typedef struct {
   Bit#(0) addr;
   Bit#(1) flag;
} FlagData deriving (Bits, Eq);

typedef struct {
   Bit#(4) hi;
   Bit#(8) lo;
} TwoFields deriving (Bits, Eq);

interface ScSplitIfc;
   (* always_ready *)
   method ShallowSplit#(AddrData) getAddrData;
   (* always_ready *)
   method ShallowSplit#(FlagData) getFlag;
   (* always_ready, always_enabled *)
   method ActionValue#(ShallowSplit#(AddrData)) avAddrData;
   (* always_ready, always_enabled *)
   method Action putAddrData(ShallowSplit#(AddrData) req);
endinterface

(* synthesize *)
module mkScSplit(ScSplitIfc);
   Reg#(Bit#(8)) r <- mkReg(8'h42);
   Reg#(Bit#(1)) f <- mkReg(1'b1);

   method ShallowSplit#(AddrData) getAddrData =
      tagged ShallowSplit (AddrData { addr: 0, data: r });

   method ShallowSplit#(FlagData) getFlag =
      tagged ShallowSplit (FlagData { addr: 0, flag: f });

   method ActionValue#(ShallowSplit#(AddrData)) avAddrData;
      r <= r + 1;
      return tagged ShallowSplit (AddrData { addr: 0, data: r });
   endmethod

   method Action putAddrData(ShallowSplit#(AddrData) req);
      r <= (unShallowSplit(req)).data;
      f <= (unShallowSplit(req)).data[0];
   endmethod
endmodule

interface ScMultiOutIfc;
   (* always_ready *)
   method ShallowSplit#(TwoFields) getTwo;
endinterface

(* synthesize *)
module mkScMultiOut(ScMultiOutIfc);
   Reg#(Bit#(12)) r <- mkReg(12'hABC);
   method ShallowSplit#(TwoFields) getTwo =
      tagged ShallowSplit (TwoFields { hi: r[11:8], lo: r[7:0] });
endmodule

typedef struct {
   Bit#(4)  a;
   Bit#(72) b;
} WideTwoFields deriving (Bits, Eq);

interface ScWideMultiOutIfc;
   (* always_ready *)
   method ShallowSplit#(WideTwoFields) getTwo;
endinterface

(* synthesize *)
module mkScWideMultiOut(ScWideMultiOutIfc);
   Reg#(WideTwoFields) r <- mkReg(WideTwoFields { a: 4'h3, b: 72'h5a });
   method ShallowSplit#(WideTwoFields) getTwo = tagged ShallowSplit r;
endmodule

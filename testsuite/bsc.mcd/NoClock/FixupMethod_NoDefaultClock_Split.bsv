import SplitPorts::*;

// the return value has more than one output port

typedef struct {
  Int#(8) f1;
  Bool f2;
} S deriving (Eq, Bits);

interface Ifc;
   method ActionValue#(ShallowSplit#(S)) m();
endinterface

(* synthesize, no_default_clock *)
module sysFixupMethod_NoDefaultClock_Split(Ifc);
   method ActionValue#(ShallowSplit#(S)) m();
      $display("Hello");
      return (tagged ShallowSplit (S { f1: 2, f2: True }));
   endmethod
endmodule

import SplitPorts::*;

typedef struct {
   Bit#(4) addr;
   Bit#(8) data;
} AddrData deriving (Bits);

(* noinline *)
function ShallowSplit#(AddrData) fnSplit(Bit#(8) x);
   return tagged ShallowSplit (AddrData { addr: truncate(x), data: x + 1 });
endfunction

// Two rules write the same register, and their conditions test one output
// port of a noinline function.  The scheduler asks the solver whether the
// conditions are exclusive.
(* synthesize *)
module sysNoinlineSplitPred();
   Reg#(Bit#(8)) r <- mkReg(0);

   rule up (unShallowSplit(fnSplit(r)).data != 5);
      r <= r + 1;
   endrule

   rule done (unShallowSplit(fnSplit(r)).data == 5);
      $display("r = %d", r);
      r <= 0;
      $finish(0);
   endrule
endmodule

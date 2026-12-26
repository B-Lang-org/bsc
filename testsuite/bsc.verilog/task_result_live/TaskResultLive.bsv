import "BDPI" function ActionValue#(Bit#(8)) fetch_value();
import "BDPI" function ActionValue#(Bit#(8)) fetch_shared();
import "BDPI" function ActionValue#(Bit#(8)) fetch_hidden();
import "BDPI" function ActionValue#(Bit#(8)) fetch_inline();
import "BDPI" function ActionValue#(Bit#(8)) fetch_wide_arg();
import "BDPI" function Bit#(128) widen(Bit#(8) x);

// The imported function's result is assigned inside the foreign-function
// block but read by a register input, which is synthesized logic.
interface TaskResultLive;
   method Bit#(8) result;
endinterface

(* synthesize *)
module mkTaskResultLive (TaskResultLive);
   Reg#(Bit#(8)) held <- mkReg(0);

   rule go;
      let v <- fetch_value();
      held <= v;
   endrule

   method result = held;
endmodule

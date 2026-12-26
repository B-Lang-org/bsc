// A method port hides a file-scope DPI import with the same name.

import "BDPI" function Bit#(8) next_value(Bit#(8) x);

interface DPINameInModule;
   method Bit#(8) next_value();
endinterface

(* synthesize *)
module mkDPINameInModule (DPINameInModule);
   Reg#(Bit#(8)) r <- mkReg(1);

   method Bit#(8) next_value() = next_value(r);
endmodule

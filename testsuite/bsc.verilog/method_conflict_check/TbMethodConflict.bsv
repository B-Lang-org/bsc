interface RawConflict;
   method Action drive(Bool ea, Bool eb);
endinterface

import "BVI" mkMethodConflict =
module mkRawConflict (RawConflict);
   default_clock clk(CLK);
   default_reset rst(RST_N);
   method drive(EN_a, EN_b) enable((*inhigh*) EN_UNUSED);
   schedule drive C drive;
endmodule

(* synthesize *)
module sysTbMethodConflict ();
   RawConflict dut <- mkRawConflict;
   Reg#(Bit#(3)) cyc <- mkReg(0);
   rule step;
      cyc <= cyc + 1;
      case (cyc)
         0: dut.drive(True, False);
         1: dut.drive(False, False);
         2: dut.drive(True, True);
         default: begin
            dut.drive(False, False);
            $finish(0);
         end
      endcase
   endrule
endmodule

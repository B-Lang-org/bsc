// A one-module design for the test of a link whose Verilog filter fails

(* synthesize *)
module sysVRegenFilter();
   Reg#(Bool) done <- mkReg(False);

   rule finish (!done);
      done <= True;
   endrule
endmodule

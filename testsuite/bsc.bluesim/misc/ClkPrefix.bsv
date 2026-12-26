(* synthesize *)
(* clock_prefix = "MYCLK" *)
module sysClkPrefix();

   Reg#(UInt#(8)) count <- mkReg(0);

   rule incr;
      count <= count + 1;
      $display("tick %0d", count);
      if (count == 3) $finish(0);
   endrule

endmodule

// The name of this module starts with "model_", like the name of the
// model/schedule file that is generated when linking for Bluesim

(* synthesize *)
module model_top ();
   Reg#(UInt#(8)) count <- mkReg(0);

   rule step;
      count <= count + 1;
      if (count == 3)
         $finish(0);
   endrule
endmodule

// One rule with many system task calls: the rule's function is a long
// sequence of statements in the module's C++ file, and writing that text
// is the deepest use of the stack in code generation.

(* synthesize *)
module mkManyDisplays (Empty);
   Reg#(Bit#(32)) r <- mkReg(0);

   rule step;
      r <= r + 1;
      for (Integer i = 0; i < 2000; i = i + 1)
         $display("v%0d %h", i, r + fromInteger(i));
   endrule
endmodule

package Bad;

// Conflicting writes force a scheduling error after elaboration.

(* synthesize *)
module mkBad(Empty);
   Reg#(Bit#(8)) r <- mkReg(0);

   rule both;
      r <= 1;
      r <= 2;
   endrule
endmodule

endpackage

package HoleErrorRule;

// A typed hole is reported also when another rule of the same module
// has a type error.

module mkHoleErrorRule(Empty);
   Reg#(Bit#(8)) r1 <- mkReg(0);
   Reg#(Bool) r2 <- mkReg(False);

   rule ra;
      r1 <= __;
   endrule

   rule rb;
      r2 <= r1;
   endrule
endmodule

endpackage

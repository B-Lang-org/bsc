// Fixtures for the flags that -verilog -c takes from the .ba: two
// modules with the same body, one of which sets a code generation flag
// for itself

(* synthesize, options = "-keep-fires" *)
module mkGenOpt();
   Reg#(Bit#(8)) x <- mkReg(0);
   rule r1 (x < 10); x <= x + 1; endrule
   rule r2 (x >= 10); x <= 0; endrule
endmodule

(* synthesize *)
module mkGenNoOpt();
   Reg#(Bit#(8)) x <- mkReg(0);
   rule r1 (x < 10); x <= x + 1; endrule
   rule r2 (x >= 10); x <= 0; endrule
endmodule

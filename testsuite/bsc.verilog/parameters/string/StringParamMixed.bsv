// Two modules with a String parameter whose generated files have different
// defaults for `BSV_PARAMETER_STRING: one is compiled with
// -system-verilog-output (through its options attribute), one without.
// The displays are in different clock cycles, so that their order does not
// depend on the simulator.

// The untyped declaration.  A literal format displays the parameter as a
// string in every simulator.
(* synthesize *)
module mkStringParamMixedPlain#(parameter String a)();
   Reg#(Bool) done <- mkReg(False);

   rule test (!done);
      $display("plain: %s", a);
      done <= True;
   endrule
endmodule

// The typed declaration.  With the parameter itself as the format, a
// simulator that needs the type displays a string only when the
// declaration is typed.
(* synthesize, options = "-system-verilog-output" *)
module mkStringParamMixedTyped#(parameter String a)();
   Reg#(Bit#(2)) count <- mkReg(0);

   rule step (count < 2);
      count <= count + 1;
   endrule

   rule test (count == 1);
      $display(a);
   endrule
endmodule

(* synthesize *)
module sysStringParamMixed();
   Reg#(Bit#(2)) count <- mkReg(0);

   Empty plain <- mkStringParamMixedPlain("the plain one");
   Empty typed <- mkStringParamMixedTyped("the typed one");

   rule step;
      count <= count + 1;
      if (count == 3) $finish(0);
   endrule
endmodule

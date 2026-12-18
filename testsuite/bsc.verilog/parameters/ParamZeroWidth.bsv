// A module parameter of width zero.  Nothing can be declared for it in
// Verilog, so the module leaves it out, as the instantiation does.

(* synthesize *)
module mkParamZeroWidth_Leaf#(parameter Bit#(0) z, parameter Bit#(4) w)
                             (ReadOnly#(Bit#(4)));
   method Bit#(4) _read = w + extend(z);
endmodule

(* synthesize *)
module mkParamZeroWidth_Sub#(parameter Bit#(0) z, parameter Bit#(4) w)
                            (ReadOnly#(Bit#(4)));
   // the value is passed on, displayed and compared
   ReadOnly#(Bit#(4)) leaf <- mkParamZeroWidth_Leaf(z, w);
   Reg#(Bool) shown <- mkReg(False);

   rule show (!shown);
      $display("z: %0d, equal to zero: %b", z, z == 0);
      shown <= True;
   endrule

   method Bit#(4) _read = leaf;
endmodule

(* synthesize *)
module sysParamZeroWidth();
   ReadOnly#(Bit#(4)) sub <- mkParamZeroWidth_Sub(0, 5);
   Reg#(Bool) done <- mkReg(False);

   rule test (!done);
      done <= True;
   endrule

   rule finish (done);
      $display("value %0d", sub);
      $finish(0);
   endrule
endmodule

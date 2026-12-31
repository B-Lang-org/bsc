// A module port of width zero.  The generated module has no such port,
// so each use takes the value 0: here a shift amount and a bit index.

(* synthesize *)
module mkModulePort_ZeroWidth_Sub#(Bit#(0) z, UInt#(0) u, Bit#(4) w)
                                  (ReadOnly#(Bit#(12)));
   method Bit#(12) _read = { w << z, w >> u, zeroExtend(w[z]) };
endmodule

(* synthesize *)
module sysModulePort_ZeroWidth();
   ReadOnly#(Bit#(12)) sub <- mkModulePort_ZeroWidth_Sub(0, 0, 5);
   Reg#(Bool) done <- mkReg(False);

   rule test (!done);
      done <= True;
   endrule

   rule finish (done);
      $display("uses %h", sub);
      $finish(0);
   endrule
endmodule

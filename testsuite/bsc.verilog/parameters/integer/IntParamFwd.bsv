// Test that an Integer parameter can be passed on to the parameters of
// submodules: unchanged to an Integer parameter, and converted to a
// narrower Bit parameter.

(* synthesize *)
module mkIntParamFwdInt #(parameter Integer val) (Empty);
   Reg#(Bool) done <- mkReg(False);

   rule show (!done);
      Bit#(12) v12 = fromInteger(val);
      $display("Integer parameter: %0d %h", val, v12);
      done <= True;
   endrule
endmodule

(* synthesize *)
module mkIntParamFwdBit #(parameter Bit#(8) v) (Empty);
   Reg#(UInt#(2)) cnt <- mkReg(0);

   rule tick (cnt < 3);
      cnt <= cnt + 1;
   endrule

   rule show (cnt == 1);
      $display("Bit parameter: %h", v);
   endrule
endmodule

(* synthesize *)
module mkIntParamFwdMid #(parameter Integer val) (Empty);
   Empty sub_int <- mkIntParamFwdInt(val);
   Empty sub_bit <- mkIntParamFwdBit(fromInteger(val));
endmodule

(* synthesize *)
module sysIntParamFwd (Empty);
   Empty mid <- mkIntParamFwdMid('h1234);
   Reg#(UInt#(3)) cyc <- mkReg(0);

   rule fin;
      cyc <= cyc + 1;
      if (cyc == 4) $finish(0);
   endrule
endmodule

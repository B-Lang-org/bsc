import Vector::*;

// The gate port of an element of the Vector of clocks collides with the
// port of another argument
(* synthesize, gate_input_clocks = "cs" *)
module sysNameCollision_Gate ( Vector#(2,Clock) cs,
                               (* port="CLK_GATE_cs_0" *) Bool b,
                               Empty ifc);
   Reg#(Bool) r1 <- mkReg(False);
   Reg#(Bool) r2 <- mkReg(False, clocked_by cs[0], reset_by noReset);

   rule r;
      r1 <= b;
   endrule

   rule r_cs;
      r2 <= !r2;
   endrule
endmodule

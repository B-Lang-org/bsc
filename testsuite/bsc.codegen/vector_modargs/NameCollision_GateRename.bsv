import Vector::*;

// The renamed gate port of an element of the Vector of clocks collides
// with the port of another argument
(* synthesize *)
module sysNameCollision_GateRename ( (* gate="G" *) Vector#(2,Clock) cs,
                                     (* port="G_0" *) Bool b,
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

// A module with designated defaults, to be instantiated from another
// package (see DefaultClockArgUser.bsv)

package DefaultClockArgPkg;

interface PkgIfc;
   method Action poke();
   method UInt#(8) count();
endinterface

(* synthesize *)
(* default_clock = "clk_in", default_reset = "rst_in" *)
module mkDefaultClockArgPkg(Clock clk_in, Reset rst_in, PkgIfc ifc);
   Reg#(UInt#(8)) ctr <- mkReg(0);

   method Action poke();
      ctr <= ctr + 1;
   endmethod

   method count = ctr;
endmodule

endpackage

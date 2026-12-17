// Instantiate a module with designated defaults from another package:
// its methods are in the domain of the clock passed as the argument

import Clocks::*;
import DefaultClockArgPkg::*;

(* synthesize *)
module sysDefaultClockArgUser();
   Clock c2 <- mkAbsoluteClock(7, 13);
   Reset r2 <- mkInitialReset(2, clocked_by c2);
   PkgIfc dut <- mkDefaultClockArgPkg(c2, r2);

   Reg#(UInt#(8)) seen <- mkReg(0, clocked_by c2, reset_by r2);

   rule r_poke;
      dut.poke();
      seen <= dut.count();
   endrule
endmodule

// The designation attributes are only applied when a module is synthesized.
// On a module which is not synthesized, they are checked but have no other
// effect: the module's default clock and reset are those of the place where
// it is instantiated (here, the default clock and reset of the parent)

(* default_clock = "clk_in", default_reset = "rst_in" *)
module mkDefaultClockArgNoSynth_Sub(Clock clk_in, Reset rst_in,
                                    Reg#(UInt#(8)) ifc);
   Reg#(UInt#(8)) r <- mkReg(0);
   return r;
endmodule

(* synthesize *)
module sysDefaultClockArgNoSynth(Clock c2, Reset r2, Empty ifc);
   Reg#(UInt#(8)) sub <- mkDefaultClockArgNoSynth_Sub(c2, r2);

   rule r_tick;
      sub <= sub + 1;
   endrule
endmodule

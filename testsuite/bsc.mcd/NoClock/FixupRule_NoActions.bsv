// A rule without actions is reported as such, not as losing its body
// for want of a clock

(* synthesize, no_default_clock *)
module sysFixupRule_NoActions();
   rule r_none;
      noAction;
   endrule
endmodule

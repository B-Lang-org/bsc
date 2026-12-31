// A rule which has no clock to default to is not reported when it is
// marked no_warn

(* synthesize, no_default_clock *)
module sysFixupRule_NoWarn();
   (* no_warn *)
   rule r_disp;
      $display("Hello");
   endrule
endmodule

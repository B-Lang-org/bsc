// A rule which can never fire is reported as such, not as losing its
// body for want of a clock

(* synthesize, no_default_clock *)
module sysFixupRule_False();
   rule r_disp (False);
      $display("Hello");
   endrule
endmodule

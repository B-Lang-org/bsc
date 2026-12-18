(* synthesize, doc = "a \"quoted\" word\nand a second line" *)
module mkCommentPrint ();
   (* doc = "back\\slash" *)
   Reg#(Bool) r <- mkRegU;

   (* doc = "on a rule\nin two lines" *)
   rule flip;
      r <= !r;
   endrule
endmodule

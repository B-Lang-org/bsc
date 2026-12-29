(* synthesize *)
module sysCharCode255();
   rule r;
      $display("<\377>");
      $finish(0);
   endrule
endmodule

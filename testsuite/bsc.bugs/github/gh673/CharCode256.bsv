(* synthesize *)
module sysCharCode256();
   rule r;
      $display("<\400>");
      $finish(0);
   endrule
endmodule

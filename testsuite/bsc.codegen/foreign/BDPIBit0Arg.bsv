import "BDPI" function Bit#(32) poly_size (Bit#(n) x, Bit#(32) size);

function Bit#(32) my_size(Bit#(n) x);
  return poly_size(x, fromInteger(valueOf(n)));
endfunction: my_size

(* synthesize *)
module mkBDPIBit0Arg ();
   rule r;
      Bit#(0) x0 = 0;
      Bit#(5) x5 = 3;
      $display("0-bit size: %0d", my_size(x0));
      $display("5-bit size: %0d", my_size(x5));
      $finish(0);
   endrule
endmodule

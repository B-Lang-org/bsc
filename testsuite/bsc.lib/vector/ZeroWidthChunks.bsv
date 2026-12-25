import Vector::*;

// toChunks and fromChunks of a zero-width value: the chunk vector is
// empty, and the bit extraction that trims the chunk padding has no
// bits to extract

(* synthesize *)
module sysZeroWidthChunks();

  rule test;
    Bit#(0) x = 0;
    Vector#(0, Bit#(8)) c = toChunks(x);
    $display("%0d", pack(c));
    Bit#(0) y = fromChunks(c);
    $display("%0d", pack(y));
    $display("%0d", pack(y == x));

    // a zero-width value that is not a Bit
    UInt#(0) ux = 0;
    Vector#(0, UInt#(4)) uc = toChunks(ux);
    UInt#(0) uy = fromChunks(uc);
    $display("%0d", pack(uy == ux));

    // a zero-width value that is itself a vector
    Vector#(3, Bit#(0)) vx = replicate(0);
    Vector#(0, Bit#(8)) vc = toChunks(vx);
    Vector#(3, Bit#(0)) vy = fromChunks(vc);
    $display("%0d", pack(vy == vx));
    $finish(0);
  endrule

endmodule

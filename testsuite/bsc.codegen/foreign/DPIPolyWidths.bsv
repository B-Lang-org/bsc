// A polymorphic function that two modules use at different widths, and
// that one of the modules uses at two widths.

import "BDPI" function Int#(n) poly_add (Int#(n) x, Int#(n) y, UInt#(32) size);

function Int#(n) my_add(Int#(n) x, Int#(n) y);
  return poly_add(x, y, fromInteger(valueOf(n)));
endfunction: my_add

interface DPIPolyWidthsSub;
   method Int#(7) get();
endinterface

(* synthesize *)
module mkDPIPolyWidthsSub (DPIPolyWidthsSub);
   Reg#(Int#(7)) r <- mkReg(1);

   rule step;
      r <= my_add(r, 3);
   endrule

   method get = r;
endmodule

(* synthesize *)
module sysDPIPolyWidths ();
   DPIPolyWidthsSub sub <- mkDPIPolyWidthsSub;
   Reg#(Int#(12)) r <- mkReg(1);
   Reg#(Int#(70)) w <- mkReg(2);

   rule step;
      r <= my_add(r, 5);
      w <= my_add(w, 7);
      $display("%0d %0d %0d", r, w, sub.get);
      if (r > 20) $finish(0);
   endrule
endmodule

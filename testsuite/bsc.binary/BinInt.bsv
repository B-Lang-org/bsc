package BinInt;

// Integer and Real constants keep their exact values when they are read
// back from the .bo file of an imported package and from the .ba file
// that the Bluesim link reads

import BinIntDefs::*;

(* synthesize *)
module sysBinInt();
   rule r;
      for (Integer i = 0; i < 27; i = i + 1) begin
         Int#(132) x = fromInteger(intVals[i]);
         $display("%h", x);
      end
      for (Integer i = 0; i < 4; i = i + 1)
         $display("%h", $realtobits(realVals[i]));
      $finish(0);
   endrule
endmodule

endpackage

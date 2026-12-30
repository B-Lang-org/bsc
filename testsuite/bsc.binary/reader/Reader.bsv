package Reader;

import List::*;
import ReaderStrings::*;

// Show the code point of a character
function Action showChar(Char c) = $display("%0d", charToInteger(c));

(* synthesize *)
module sysReader(Empty);
   rule show;
      $display(marker);
      $display("%0d characters:", stringLength(multibyte));
      joinActions(map(showChar, stringToCharList(multibyte)));
      $display("%0d characters", stringLength(empty));
      $finish(0);
   endrule
endmodule

endpackage

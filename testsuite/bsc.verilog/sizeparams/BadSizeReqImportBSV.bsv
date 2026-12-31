package BadSizeReqImportBSV;

import SizeReqLeaf::*;

// The module from the other package has a port of width TLog#(m), and
// TLog#(1) is 0
(* synthesize *)
module sysBadSizeReqImportBSV(Empty);
   IfcLeafReq#(8, 1) c <- mkLeafReq;
endmodule

endpackage

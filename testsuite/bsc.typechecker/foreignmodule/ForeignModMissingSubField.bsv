interface SubIfc;
  method Bool get_val();
  method Action put_val(Bool x);
endinterface

interface Ifc;
  interface SubIfc sub_ifc;
endinterface

import "BVI" MOD =
module mkMod ( Ifc );
  interface SubIfc sub_ifc;
    method put_val (D_IN) enable (EN);
  endinterface
  schedule sub_ifc.put_val C sub_ifc.put_val;
endmodule

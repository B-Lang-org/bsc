package SpecNameTmplA;

interface NameTmplIfc#(numeric type w);
   method Bit#(8) val;
endinterface

// at w = 8 the specialization of this module is named mkNameTmpl_s_8
(* synthesize *)
module mkNameTmpl(NameTmplIfc#(w));
   method val = 1;
endmodule

endpackage

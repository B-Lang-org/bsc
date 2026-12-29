// The specialization of model_sysSpecModel at size 8 would be named
// model_sysSpecModel_s_8, which is the name of the schedule files of the
// top module sysSpecModel_s_8.
interface ModelNameIfc#(numeric type w);
   method Bit#(w) get;
endinterface

(* synthesize *)
module model_sysSpecModel(ModelNameIfc#(w));
   method get = 3;
endmodule

(* synthesize *)
module sysSpecModel_s_8(Empty);
   ModelNameIfc#(8) m <- model_sysSpecModel;
   rule r;
      $display("%h", m.get);
      $finish(0);
   endrule
endmodule

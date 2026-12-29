// The name of the submodule has 101 characters.  bsc shortens the names of
// generated files when the name of a module has more than 100 characters.
interface LongNameIfc;
   method Bit#(8) get;
endinterface

(* synthesize *)
module mkLongNamexxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx(LongNameIfc);
   method get = 5;
endmodule

(* synthesize *)
module sysLongModuleName();
   LongNameIfc m <- mkLongNamexxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx;
   rule show;
      $display("%h", m.get);
      $finish(0);
   endrule
endmodule

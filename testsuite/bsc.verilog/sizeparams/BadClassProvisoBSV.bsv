typeclass CustomNum#(numeric type n);
   function Bit#(n) customZero();
endtypeclass

interface BadClassIfc#(numeric type w);
   method Bit#(w) get();
endinterface

(* synthesize *)
module mkBadClassProviso (BadClassIfc#(w)) provisos (CustomNum#(w));
   method Bit#(w) get() = customZero();
endmodule

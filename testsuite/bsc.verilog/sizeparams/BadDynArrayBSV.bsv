interface DynArrIfc#(numeric type w);
   method Bit#(8) lookup(Bit#(w) idx, Bit#(8) a, Bit#(8) b, Bit#(8) c, Bit#(8) d);
endinterface

(* synthesize *)
module mkBadDynArray (DynArrIfc#(w));
   method Bit#(8) lookup(Bit#(w) idx, Bit#(8) a, Bit#(8) b, Bit#(8) c, Bit#(8) d);
      Bit#(8) arr[4] = { a, b, c, d };
      return arr[idx];
   endmethod
endmodule

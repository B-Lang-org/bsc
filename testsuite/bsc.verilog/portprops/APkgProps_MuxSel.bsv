// The selectors of a data mux are uses.  Three (exclusive) methods set
// the wire with different data, making a three-arm data mux, and the
// wire's validity is discarded (validValue): every enable selects an
// arm of the mux, so none is "unused".  (APkgProps_EnFold has the
// two-arm case, in which the mux optimization absorbs a selector.)

interface MuxSel3;
   method Action set1(Bit#(8) a);
   method Action set2(Bit#(8) a);
   method Action set3(Bit#(8) a);
   method Bit#(8) get();
endinterface

(* synthesize *)
module mkMuxSel3 (MuxSel3);
   RWire#(Bit#(8)) w <- mkRWire;

   method Action set1(a);
      w.wset(a);
   endmethod

   method Action set2(a);
      w.wset(a + 1);
   endmethod

   method Action set3(a);
      w.wset(a + 2);
   endmethod

   method Bit#(8) get() = validValue(w.wget);
endmodule

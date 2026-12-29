// A negative constant that depends on the size, shifted right by less than
// the width and by more than the width.
interface SignedShiftIfc#(numeric type w);
   method Bit#(w) byOne;
   method Bit#(w) byMany;
   method Bit#(w) posByMany;
endinterface

(* synthesize *)
module mkSignedShift(SignedShiftIfc#(w));
   Bit#(w) kw = fromInteger(valueOf(w));
   Int#(w) kn = unpack(~kw);
   Int#(w) kp = unpack(kw >> 1);
   method byOne = pack(kn >> 1);
   method byMany = pack(kn >> 200);
   method posByMany = pack(kp >> 200);
endmodule

(* synthesize *)
module sysSpecSignedShiftBSV(Empty);
   SignedShiftIfc#(8) a <- mkSignedShift;
   SignedShiftIfc#(70) b <- mkSignedShift;
   rule r;
      $display("%h %h %h", a.byOne, a.byMany, a.posByMany);
      $display("%h %h %h", b.byOne, b.byMany, b.posByMany);
      $finish(0);
   endrule
endmodule

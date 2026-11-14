import GetPut::*;

// a type that is not in Bits
typedef union tagged { Bool A; Integer B; } L;

// the method "put" is declared in the library
(* synthesize *)
module mkEBadIfcType_library (Put#(L));
   method Action put(L x);
      noAction;
   endmethod
endmodule

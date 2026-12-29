import RegFile::*;

typedef Bit#(4) Idx;

interface Ifc;
   method ActionValue#(Bool) m(Idx i);
endinterface

// The RegFile form of MethodEnableToArgMux.bsv.  The rule and the method
// conflict, so their reads share a port of the memory, and the enable of
// the method selects the address of that port.
(* synthesize *)
module sysRegFileEnableToArgMux (Ifc);
   RegFile#(Idx, Bool) rf <- mkRegFileFull;
   Reg#(Idx) ptr <- mkRegU;

   rule r;
      ptr <= ptr + 1;
      $display(rf.sub(ptr));
   endrule

   method ActionValue#(Bool) m(Idx i);
      ptr <= ptr + i; // this makes the rule conflict with the method
      return rf.sub(i);
   endmethod

endmodule

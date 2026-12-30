package SameCode;

import Vector::*;
import RegFile::*;

// The same comparison is made in two methods.  The second one takes its
// Eq dictionary from the package pool, and the generated code must be
// the code that is generated without the pool.

interface Sel;
   method int read1(Bit#(4) addr);
   method int read2(Bit#(4) addr);
   method Action write(Bit#(4) addr, int data, Bit#(1) flag);
endinterface

(* synthesize *)
module mkSameCode(Sel);
   Vector#(4, RegFile#(Bit#(4), int)) files <- replicateM(mkRegFileFull);
   Vector#(16, Reg#(Bit#(1))) flags <- replicateM(mkReg(0));

   method int read1(Bit#(4) addr);
      let f = (flags[addr] == 0) ? files[0] : files[2];
      return f.sub(addr);
   endmethod

   method int read2(Bit#(4) addr);
      let f = (flags[addr] == 0) ? files[1] : files[3];
      return f.sub(addr);
   endmethod

   method Action write(Bit#(4) addr, int data, Bit#(1) flag);
      files[0].upd(addr, data);
      files[1].upd(addr, data);
      flags[addr] <= flag;
   endmethod
endmodule

endpackage

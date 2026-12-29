// Callers that can never fire in the same cycle are not affected by the
// conflict of a method with itself (see MethodForeignSelfConflict.bsv):
// there is no urgency to choose.

interface PingIfc;
   method Action ping();
endinterface

(* synthesize *)
module mkForeignSelfExclusiveSub(PingIfc);
   method Action ping();
      $display("ping");
   endmethod
endmodule

(* synthesize *)
module sysMethodForeignSelfConflictExclusive(Empty);
   PingIfc s <- mkForeignSelfExclusiveSub;
   Reg#(UInt#(4)) cyc <- mkReg(0);

   rule r1 (cyc == 1);
      s.ping();
   endrule

   rule r2 (cyc == 2);
      s.ping();
   endrule

   rule step;
      cyc <= cyc + 1;
   endrule
endmodule

// A rule cannot call a method twice when the method conflicts with
// itself (see MethodForeignSelfConflict.bsv).

interface PingIfc;
   method Action ping();
endinterface

(* synthesize *)
module mkForeignSelfTwiceSub(PingIfc);
   method Action ping();
      $display("ping");
   endmethod
endmodule

(* synthesize *)
module sysMethodForeignSelfConflictTwice(Empty);
   PingIfc s <- mkForeignSelfTwiceSub;
   Reg#(Bool) go <- mkReg(True);

   rule both (go);
      s.ping();
      s.ping();
      go <= False;
   endrule
endmodule

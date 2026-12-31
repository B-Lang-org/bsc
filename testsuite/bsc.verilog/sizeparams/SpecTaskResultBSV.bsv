// The result of a system task is used only at the sizes where a comparison
// with the size selects it.  The call itself runs at every size.
interface TaskResultIfc#(numeric type w);
   method Action go(Bit#(w) x);
   method Bit#(64) get;
endinterface

(* synthesize *)
module mkTaskResult(TaskResultIfc#(w));
   Reg#(Bit#(64)) r <- mkReg(0);
   Bit#(8) k = fromInteger(valueOf(w));
   method Action go(Bit#(w) x);
      Bool t <- $test$plusargs("probe");
      Bit#(64) v = (k > 3) ? (t ? 64'd5 : 64'd9) : 64'd7;
      r <= (x == 0) ? v : v + 1;
   endmethod
   method get = r;
endmodule

(* synthesize *)
module sysSpecTaskResultBSV(Empty);
   TaskResultIfc#(2) a <- mkTaskResult;
   TaskResultIfc#(6) b <- mkTaskResult;
   Reg#(Bit#(3)) step <- mkReg(0);
   rule r0 (step < 3);
      a.go(1);
      b.go(0);
      step <= step + 1;
   endrule
   rule r1 (step == 3);
      $display("a=%0d b=%0d", a.get, b.get);
      $finish(0);
   endrule
endmodule

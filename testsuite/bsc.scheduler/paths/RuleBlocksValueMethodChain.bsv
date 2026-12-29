// A rule blocks a value method, and the value method blocks a second rule
// that drives an output.
interface ChainSubIfc;
   method Action am();
   method Bit#(8) vm();
endinterface

(* synthesize *)
module mkRuleBlocksValueMethodChainSub(ChainSubIfc);
   Reg#(Bit#(8)) r <- mkReg(0);
   PulseWire pw <- mkPulseWire;
   method Action am();
      r <= r + 1;
      pw.send;
   endmethod
   method Bit#(8) vm();
      return pw ? r : 0;
   endmethod
endmodule

interface ChainIfc;
   method Action put();
   method Bit#(8) val();
   method Bool out();
endinterface

(* synthesize *)
(* descending_urgency = "r1, val", descending_urgency = "val, r2" *)
module mkRuleBlocksValueMethodChain(ChainIfc);
   RWire#(Bit#(1)) rw <- mkRWire;
   PulseWire ow <- mkPulseWire;
   ChainSubIfc s1 <- mkRuleBlocksValueMethodChainSub;
   ChainSubIfc s2 <- mkRuleBlocksValueMethodChainSub;

   rule r1 (isValid(rw.wget));
      s1.am;
   endrule

   rule r2;
      s2.am;
      ow.send;
   endrule

   method Action put();
      rw.wset(1);
   endmethod

   method Bit#(8) val();
      return s1.vm + s2.vm;
   endmethod

   method Bool out();
      return ow;
   endmethod
endmodule

// A wire whose only setter is in a rule which can never fire.  The
// call is the only use of the wire's port, so it is connected with no
// mux: the wire's data is the setter's argument whether or not the
// rule fires.  The output is therefore not "const", and the argument
// is not "unused".

interface DeadSet_Out;
   method Bit#(8) out;
endinterface

(* synthesize *)
module mkDeadSet #(Bit#(8) din) (DeadSet_Out);
   RWire#(Bit#(8)) w <- mkRWire;
   PulseWire pw <- mkPulseWire;

   // nothing sends pw, so this rule never fires
   rule setter (pw);
      w.wset(din);
   endrule

   method out = validValue(w.wget);
endmodule

// The same through a hierarchy: the parent's default "Ports:" comment
// is deduced from the properties recorded for the child.

interface DeadSet_Put;
   method Action put(Bit#(8) x);
   method Bit#(8) out;
endinterface

(* synthesize *)
module mkDeadSetChild (DeadSet_Put);
   Wire#(Bit#(8)) inw <- mkWire;
   RWire#(Bit#(8)) w <- mkRWire;
   PulseWire pw <- mkPulseWire;

   rule copy (pw);
      w.wset(inw);
   endrule

   method Action put(Bit#(8) x);
      inw <= x;
   endmethod

   method out = validValue(w.wget);
endmodule

(* synthesize *)
module mkDeadSetParent (DeadSet_Put);
   DeadSet_Put c <- mkDeadSetChild;

   method Action put(Bit#(8) x);
      c.put(x);
   endmethod

   method out = c.out;
endmodule

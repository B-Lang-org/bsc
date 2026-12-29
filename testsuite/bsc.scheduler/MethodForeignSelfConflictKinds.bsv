// The relation of a method with itself for the kinds of foreign call
// (see MethodForeignSelfConflict.bsv).  The relations are read from the
// header of the generated Verilog (-show-method-conf).

interface KindsIfc;
   method ActionValue#(Bit#(8)) show();
   method ActionValue#(Bit#(8)) open();
   method ActionValue#(Bit#(8)) stamp();
   method ActionValue#(Bit#(8)) plain();
endinterface

(* synthesize *)
module mkForeignSelfKinds(KindsIfc);
   Reg#(Bit#(8)) r <- mkReg(7);

   // A system task in an ActionValue method
   method ActionValue#(Bit#(8)) show();
      $display("show");
      return r;
   endmethod

   // A system task that returns a value and has a side effect
   method ActionValue#(Bit#(8)) open();
      File f <- $fopen("MethodForeignSelfConflictKinds.txt", "w");
      return (f == InvalidFile) ? 0 : r;
   endmethod

   // Reading the simulation time has no side effect, so this method
   // stays conflict-free with itself
   method ActionValue#(Bit#(8)) stamp();
      let t <- $stime;
      return truncate(t);
   endmethod

   // No foreign call
   method ActionValue#(Bit#(8)) plain();
      return r;
   endmethod
endmodule

// A method that only forwards to a method with a foreign call
interface ShowIfc;
   method ActionValue#(Bit#(8)) show();
endinterface

(* synthesize *)
module mkForeignSelfForward(ShowIfc);
   KindsIfc k <- mkForeignSelfKinds;

   method ActionValue#(Bit#(8)) show();
      let v <- k.show;
      return v;
   endmethod
endmodule

// A split method whose branches only call a system task
interface SplitIfc;
   method Action m();
   method Action flip();
endinterface

(* synthesize *)
module mkForeignSelfSplit(SplitIfc);
   Reg#(Bool) b <- mkReg(False);

   method Action m();
      (* split *)
      if (b)
         $display("m true");
      else
         $display("m false");
   endmethod

   method Action flip();
      b <= !b;
   endmethod
endmodule

// Reading the simulation time is exempt on its own, while a return-value
// dependency on a method argument still makes the method conflict with itself
interface StampArgIfc;
   method ActionValue#(Bit#(8)) stampArg(Bit#(8) off);
endinterface

(* synthesize *)
module mkForeignSelfStampArg(StampArgIfc);
   method ActionValue#(Bit#(8)) stampArg(Bit#(8) off);
      let t <- $stime;
      return truncate(t) + off;
   endmethod
endmodule

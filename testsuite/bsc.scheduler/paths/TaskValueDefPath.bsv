// Test the edges that path analysis makes to a local def that holds the
// value of a task: from the enable of the action and from the condition
// of the task.

interface ExprIfc;
   method ActionValue#(Bit#(32)) fmt();
endinterface

// The method returns an expression of the task value, so the value is held
// by a local def.  The enable of the method is the only input of that def.
(* synthesize *)
module mkTaskValueDefPath_En (ExprIfc);
   method ActionValue#(Bit#(32)) fmt();
      Bit#(32) s <- $swriteAV("%0d", 32'd7);
      return s + 1;
   endmethod
endmodule

interface CondIfc;
   method Action   setCond(Bool c);
   method Bit#(32) getOut();
endinterface

// The task has a condition.  The write to the wire has the same condition,
// so the paths of the module are the same with and without the edge from
// the condition to the def.  The test reads that edge in the dump of the
// path graph.
(* synthesize *)
module mkTaskValueDefPath_Cond (CondIfc);
   Wire#(Bit#(32)) w <- mkWire;

   method Action setCond(Bool c);
      if (c) begin
         Bit#(32) s <- $swriteAV("%0d", 32'd7);
         w <= s;
      end
   endmethod

   method Bit#(32) getOut() = w;
endmodule

// Rules and methods that both execute foreign tasks and share no state
// instance.  Their disjointness is read for task-order edges (and method
// conflict/earliness scheduling) even under -verilog -no-elab.

(* synthesize *)
module sysForeignDisjoint#(parameter Bit#(2) cfg)(Empty);
   rule a (cfg == 0); $display("a"); endrule
   rule b (cfg == 1); $display("b"); endrule
endmodule

interface ForeignIfc;
   method ActionValue#(Bit#(32)) first();
   method ActionValue#(Bit#(32)) second();
endinterface

(* synthesize *)
module mkForeignSub#(parameter Bit#(2) cfg)(ForeignIfc);
   method ActionValue#(Bit#(32)) first() if (cfg == 0);
      let t <- $stime;
      return t;
   endmethod
   method ActionValue#(Bit#(32)) second() if (cfg == 1);
      let t <- $stime;
      return t;
   endmethod
endmodule

(* synthesize *)
module sysForeignCaller(Empty);
   ForeignIfc sub <- mkForeignSub(0);
   rule call_both;
      let x <- sub.first;
      let y <- sub.second;
      $display(x + y);
   endrule
endmodule

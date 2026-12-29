// Test that APaths tracks paths through a task when an ActionValue interface
// method directly returns its ATaskValue (aif_value), reporting
// (fmt_x, EN_fmt) -> fmt and rejecting a combinational loop with G0032.

interface SubIfc;
   method ActionValue#(Bit#(32)) fmt(Bit#(32) x);
endinterface

(* synthesize *)
module mkTaskValueMethodPath_Sub (SubIfc);
   method ActionValue#(Bit#(32)) fmt(Bit#(32) x);
      Bit#(32) s <- $swriteAV("%0d", x);
      return s;
   endmethod
endmodule

(* synthesize *)
module sysTaskValueMethodPath ();
   SubIfc sub <- mkTaskValueMethodPath_Sub;
   Wire#(Bit#(32)) w1 <- mkDWire(0);
   Wire#(Bit#(32)) w2 <- mkDWire(0);

   rule r1;
      let y <- sub.fmt(w1);
      w2 <= y;
   endrule

   rule r2;
      w1 <= w2;
   endrule
endmodule

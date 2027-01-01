// A module in which the order of the tasks of method m and rule r, if it is
// exported, closes a path from the scheduling of method mB to its execution
// (mB, r0, m, r, mB).

interface SubIfc;
   method Action m();
   method Action mB();
   method Bit#(32) get();
endinterface

// The result of the task of rule r is only stored in a register: the order
// is not exported and the module compiles.
module mkTaskBetweenMethods_Cycle_Reg (SubIfc);
   Reg#(Bit#(32)) x  <- mkReg(0);
   Reg#(Bit#(32)) y  <- mkReg(0);
   Reg#(Bit#(32)) z  <- mkReg(0);
   Reg#(Bit#(32)) w  <- mkReg(0);
   Reg#(Bit#(32)) tr <- mkReg(0);

   rule r0;
      x <= y + z;
   endrule

   rule r;
      let t <- $stime();
      tr <= t + w;
   endrule

   method Action m();
      $display("m z=%0d", z);
      z <= z + 1;
   endmethod

   method Action mB();
      y <= x + 1;
      w <= 5;
   endmethod

   method Bit#(32) get() = tr;
endmodule

// The result goes to a wire that method get reads: the order is exported,
// and the path is an error (G0095).
module mkTaskBetweenMethods_Cycle_Wire (SubIfc);
   Reg#(Bit#(32)) x  <- mkReg(0);
   Reg#(Bit#(32)) y  <- mkReg(0);
   Reg#(Bit#(32)) z  <- mkReg(0);
   Reg#(Bit#(32)) w  <- mkReg(0);
   Wire#(Bit#(32)) tw <- mkDWire(0);

   rule r0;
      x <= y + z;
   endrule

   rule r;
      let t <- $stime();
      tw <= t + w;
   endrule

   method Action m();
      $display("m z=%0d", z);
      z <= z + 1;
   endmethod

   method Action mB();
      y <= x + 1;
      w <= 5;
   endmethod

   method Bit#(32) get() = tw;
endmodule

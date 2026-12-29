// A task in a method (incr) and a task in a rule (show) get no order from
// the tasks alone.  The caller rule calls incr and also set, which rule show
// must precede; Bluesim replaces both methods with the caller rule and must
// still find an order.

interface SubIfc;
   method Action incr();
   method Action set(Bit#(8) v);
endinterface

(* synthesize *)
module mkTaskBetweenMethods_MethAndRule_Sub (SubIfc);
   Reg#(Bit#(8)) rg  <- mkReg(0);
   Reg#(Bit#(8)) cnt <- mkReg(0);

   rule show;
      $display("show rg=%0d", rg);
   endrule

   method Action incr();
      cnt <= cnt + 1;
      $display("incr cnt=%0d", cnt);
   endmethod

   method Action set(Bit#(8) v);
      rg <= v;
   endmethod
endmodule

(* synthesize *)
module sysTaskBetweenMethods_MethAndRule ();
   SubIfc sub <- mkTaskBetweenMethods_MethAndRule_Sub;
   Reg#(Bit#(8)) cyc <- mkReg(0);

   rule caller (cyc < 3);
      sub.incr();
      sub.set(cyc + 1);
   endrule

   rule tick;
      cyc <= cyc + 1;
      if (cyc == 4) $finish(0);
   endrule
endmodule

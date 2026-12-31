// Two methods of different clock domains that both call a system task.
// Nothing orders them against each other, so the schedule of each domain
// must not refer to a method of the other domain.

interface TaskMethodsTwoDomains;
   method Action showA();
   method Action showB();
endinterface

(* synthesize *)
module sysTaskMethodsTwoDomains (Clock clkB, Reset rstB,
                                 TaskMethodsTwoDomains ifc);
   Reg#(Bit#(8)) a <- mkReg(0);
   Reg#(Bit#(8)) b <- mkReg(0, clocked_by clkB, reset_by rstB);

   method Action showA();
      $display("a = %0d", a);
      a <= a + 1;
   endmethod

   method Action showB();
      $display("b = %0d", b);
      b <= b + 1;
   endmethod
endmodule

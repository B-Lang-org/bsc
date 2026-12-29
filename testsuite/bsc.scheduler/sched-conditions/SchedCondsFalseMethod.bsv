// Method m1 is never ready; it writes the register that m2 writes.
interface SchedCondsFalseMethodIfc;
  method Action m1();
  method Action m2();
endinterface
(* synthesize *)
module mkSchedCondsFalseMethod(SchedCondsFalseMethodIfc);
  Reg#(Bit#(8)) r <- mkRegU;
  method Action m1() if (False);
    r <= 1;
  endmethod
  method Action m2();
    r <= 2;
  endmethod
endmodule

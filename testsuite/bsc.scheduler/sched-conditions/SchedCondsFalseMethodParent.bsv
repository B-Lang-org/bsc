interface SchedCondsFalseMethodSub;
  method Action m1();
  method Action m2();
endinterface

(* synthesize *)
module mkSchedCondsFalseMethodSub(SchedCondsFalseMethodSub);
  Reg#(Bit#(8)) r <- mkRegU;
  Reg#(Bit#(8)) s <- mkRegU;
  // m1 is never ready, so it cannot conflict with m2
  method Action m1() if (False);
    r <= 1;
  endmethod
  method Action m2() if (s != 0);
    r <= 2;
  endmethod
endmodule

(* synthesize *)
module mkSchedCondsFalseMethodParent(Empty);
  SchedCondsFalseMethodSub sub <- mkSchedCondsFalseMethodSub;
  rule both;
    sub.m1;
    sub.m2;
  endrule
endmodule

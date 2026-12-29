// With -no-remove-false-rules the rule "dead" stays in the schedule.
(* synthesize *)
module mkSchedCondsFalseRule(Empty);
  Reg#(Bit#(8)) y <- mkRegU;
  Reg#(Bit#(8)) r <- mkRegU;
  rule dead (False);
    r <= 1;
  endrule
  rule live (y == 0);
    r <= 2;
  endrule
endmodule

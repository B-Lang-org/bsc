// Empty actions at other positions of a rule.  An implicit condition on an
// empty action still guards the rule, and statements with and without
// actions pass a value along in one loop.

// Every third call has an action; each call passes the value on.
function ActionValue#(Integer) step(Integer i, Integer acc);
   actionvalue
      if (i % 3 == 0) $display("step %0d", i);
      return acc + i;
   endactionvalue
endfunction

(* synthesize *)
module sysWhenNoActionBind(Empty);

  Reg#(Bit#(6)) r <- mkReg(0);

  // guarded empty action between two actions
  rule middle (r < 4);
    $display("middle before %0d", r);
    when(r[0] == 0, noAction);
    $display("middle after %0d", r);
  endrule

  // guarded empty action as the last statement
  rule last (r >= 4 && r < 8);
    $display("last %0d", r);
    when(r[0] == 0, noAction);
  endrule

  // guarded empty action in a nested block, after unguarded empty actions
  rule nested (r >= 8 && r < 12);
    noAction;
    action
      noAction;
      when(r[0] == 0, noAction);
    endaction
    $display("nested %0d", r);
  endrule

  rule loop (r == 12);
    Integer acc = 0;
    for (Integer i = 0; i < 8; i = i + 1)
      acc <- step(i, acc);
    $display("sum %0d", acc);
  endrule

  rule inc;
    r <= r + 1;
  endrule

  rule exit (r == 13);
    $finish(0);
  endrule

endmodule

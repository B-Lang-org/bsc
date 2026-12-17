// The default clock has a gate port, because the port is given a name
// (even though the gate is also marked as inhigh), and that name clashes
// with the port of an argument
(* synthesize, default_clock_gate = "G", default_gate_inhigh *)
module sysNameClashGate((* port = "G" *) Bool g_in, Empty ifc);

  Reg#(Bool) r1 <- mkReg(False);

  rule r;
    r1 <= g_in;
  endrule

endmodule

// The clock argument has a gate port, because the port is given a name
// (even though the gate is also marked as unused), and that name clashes
// with the port of another argument
(* synthesize *)
module sysNameClashGate2((* gate = "G", gate_unused *) Clock clk2,
                         (* port = "G" *) Bool g_in,
                         Empty ifc);

  Reg#(Bool) r1 <- mkReg(False);
  Reg#(Bool) r2 <- mkReg(True, clocked_by clk2, reset_by noReset);

  rule r;
    r1 <= g_in;
  endrule

  rule r_clk2;
    r2 <= !r2;
  endrule

endmodule

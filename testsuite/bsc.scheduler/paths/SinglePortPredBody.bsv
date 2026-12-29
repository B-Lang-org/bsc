// A one-ported method read with one argument in a rule predicate and with
// another argument in a rule body needs two ports.  The scheduler reports
// that (G0002).  The path analysis runs first and must not report a path
// through an argument mux (G0033) for a read that cannot share a port.

interface PassSub;
   method Bit#(8) f(Bit#(4) a);
endinterface

(* synthesize *)
module mkSinglePortPredBody_Pass (PassSub);
   method Bit#(8) f(Bit#(4) a) = zeroExtend(a);
endmodule

(* synthesize *)
module sysSinglePortPredBody ();
   PassSub s <- mkSinglePortPredBody_Pass;
   Reg#(Bit#(4)) a1 <- mkReg(0);
   Reg#(Bit#(4)) a2 <- mkReg(1);
   Reg#(Bit#(8)) y <- mkReg(0);

   rule r1 (s.f(a1) == 0);
      y <= s.f(a1) + 1;
   endrule

   rule r2;
      y <= s.f(a2) + 2;
   endrule
endmodule

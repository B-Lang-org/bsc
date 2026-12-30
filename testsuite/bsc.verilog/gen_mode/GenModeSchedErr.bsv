// A module whose elaboration ends in a scheduling error (an urgency cycle)

(* synthesize *)
module mkGenSchedErr();
   Reg#(Bit#(8)) x <- mkReg(0);
   (* descending_urgency = "r1, r2" *)
   rule r1; x <= x + 1; endrule
   (* descending_urgency = "r2, r1" *)
   rule r2; x <= x + 2; endrule
endmodule

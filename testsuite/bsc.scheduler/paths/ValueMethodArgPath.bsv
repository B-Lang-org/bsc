// Combinational value methods with arguments (single-arg, multi-arg,
// unused arg, pure combinational, and always_ready): bsc must record paths
// from every live argument port to its output port and omit unused ones.
interface ValIfc;
   method Bit#(8) add(Bit#(8) x);
   method Bit#(8) mix(Bit#(8) a, Bit#(8) b);
   method Bit#(8) ign(Bit#(8) x);
endinterface

(* synthesize *)
module mkValueMethodArgPath (ValIfc);
   Reg#(Bit#(8)) r <- mkReg(0);
   method Bit#(8) add(Bit#(8) x) = r + x;
   method Bit#(8) mix(Bit#(8) a, Bit#(8) b) = a + b + r;
   method Bit#(8) ign(Bit#(8) x) = r;
endmodule

interface PureCombIfc;
   method Bit#(8) f(Bit#(8) x);
endinterface

(* synthesize, always_ready *)
module mkPureCombValArgPath (PureCombIfc);
   method Bit#(8) f(Bit#(8) x) = x + 1;
endmodule

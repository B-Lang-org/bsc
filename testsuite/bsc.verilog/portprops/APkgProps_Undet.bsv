// Two don't-care values are not known to be equal: each is chosen
// separately.  So the condition of rule "copy" is not a contradiction,
// the rule is not known to be dead, and "c" is a use.  (Don't-care
// values remain in the deduction's input only with
// -opt-undetermined-vals.)

interface Undet_Ifc;
   method Bit#(8) out;
endinterface

(* synthesize *)
module mkAPkgProps_Undet #(Bit#(8) din, Bool c) (Undet_Ifc);
   RWire#(Bool) w1 <- mkRWire;
   RWire#(Bool) w2 <- mkRWire;
   Reg#(Bit#(8)) q <- mkReg(0);

   rule set1;
      w1.wset(?);
   endrule

   rule set2;
      w2.wset(?);
   endrule

   rule copy (validValue(w1.wget) && !validValue(w2.wget) && c);
      q <= din;
   endrule

   method out = q;
endmodule

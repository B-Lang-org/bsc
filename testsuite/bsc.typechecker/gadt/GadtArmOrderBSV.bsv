package GadtArmOrderBSV;
// The arm that stores a type equality comes first: in a case statement of
// a rule and in a case expression.
(* synthesize *)
module sysGadtArmOrderBSV(Empty);
   Reg#(Bit#(4)) s <- mkReg(0);
   Reg#(Bool) done <- mkReg(False);
   NatCmp#(5, 5) c = cmpNat;
   StrEq#("a", "a") e = eqStr;
   rule go (!done);
      case (c) matches
         tagged NatEq: s <= 3;
         tagged NatLt: s <= 4;
         tagged NatGt: s <= 5;
      endcase
      done <= True;
   endrule
   rule show (done);
      Bit#(4) v = case (e) matches
                     tagged StrSame: 7;
                     tagged StrDiff: 8;
                  endcase;
      $display("%0d %0d", s, v);
      $finish(0);
   endrule
endmodule
endpackage

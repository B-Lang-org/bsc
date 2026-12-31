package GadtModuleBindBSV;
// A case with refining arms on the right of a bind in a module.
module mkStage#(Bit#(n) x)(Reg#(Bit#(8)));
   NatCmp#(n, 8) c = cmpNat;
   Reg#(Bit#(8)) r <- case (c) matches
                         tagged NatLt: mkReg(zeroExtend(x));
                         tagged NatEq: mkReg(x);
                         tagged NatGt: mkReg(truncate(x));
                      endcase;
   return r;
endmodule

(* synthesize *)
module sysGadtModuleBindBSV(Empty);
   Reg#(Bit#(8)) a <- mkStage(3'd5);
   rule r;
      $display("%0d", a);
      $finish(0);
   endrule
endmodule
endpackage

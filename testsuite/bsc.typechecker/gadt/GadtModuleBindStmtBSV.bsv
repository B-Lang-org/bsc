package GadtModuleBindStmtBSV;
// A case statement with refining arms in a module; each arm has a bind.
module mkStage#(Bit#(n) x)(Reg#(Bit#(8)));
   NatCmp#(n, 8) c = cmpNat;
   Reg#(Bit#(8)) r;
   case (c) matches
      tagged NatLt: begin Reg#(Bit#(8)) t <- mkReg(zeroExtend(x)); r = t; end
      tagged NatEq: begin Reg#(Bit#(8)) t <- mkReg(x); r = t; end
      tagged NatGt: begin Reg#(Bit#(8)) t <- mkReg(truncate(x)); r = t; end
   endcase
   return r;
endmodule

(* synthesize *)
module sysGadtModuleBindStmtBSV(Empty);
   Reg#(Bit#(8)) a <- mkStage(3'd5);
   Reg#(Bit#(8)) b <- mkStage(16'h1234);
   rule r;
      $display("%0d %0h", a, b);
      $finish(0);
   endrule
endmodule
endpackage

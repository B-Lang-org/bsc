interface SatGuardIfc#(numeric type w);
   method Action load(Bit#(w) v);
   method Bit#(w) read();
endinterface

(* synthesize *)
module mkSatGuard (SatGuardIfc#(w));
   Reg#(Bit#(w)) x <- mkReg(0);
   Reg#(Bool)    en <- mkReg(False);

   rule incZero (en && x == 0);
      x <= x + 1;
      en <= False;
   endrule

   rule incNonZero (en && x != 0);
      x <= x + 2;
      en <= False;
   endrule

   method Action load(Bit#(w) v) if (!en);
      x <= v;
      en <= True;
   endmethod

   method Bit#(w) read() if (!en) = x;
endmodule

(* synthesize *)
module sysSatGuardsBSV ();
   SatGuardIfc#(1) s1 <- mkSatGuard;
   SatGuardIfc#(8) s8 <- mkSatGuard;

   Reg#(Bit#(3)) step <- mkReg(0);
   Reg#(Bool)    ok   <- mkReg(True);

   rule s0 (step == 0);
      s1.load(0);
      s8.load(0);
      step <= 1;
   endrule

   rule s1r (step == 1);
      Bool pass = (s1.read == 1'b1) && (s8.read == 8'd1);
      ok <= ok && pass;
      s1.load(1);
      s8.load(5);
      step <= 2;
   endrule

   rule s2r (step == 2);
      Bool pass = (s1.read == 1'b1) && (s8.read == 8'd7);
      $display("SatGuardsBSV: %s", (ok && pass) ? "PASS" : "FAIL");
      step <= 3;
   endrule

   rule finish (step == 3);
      $finish(0);
   endrule
endmodule

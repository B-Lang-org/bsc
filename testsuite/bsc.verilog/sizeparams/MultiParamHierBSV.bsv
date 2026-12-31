interface LeafIfc#(numeric type n, numeric type m);
   method Bit#(TAdd#(n, m)) combine(Bit#(n) a, Bit#(m) b);
   method Bit#(n) biased(Bit#(n) a);
endinterface

(* synthesize *)
module mkLeaf #(parameter Bit#(n) bias) (LeafIfc#(n, m));
   Reg#(Bit#(n)) r <- mkReg(bias);

   method Bit#(TAdd#(n, m)) combine(Bit#(n) a, Bit#(m) b) = {a + r, b};
   method Bit#(n) biased(Bit#(n) a) = a + bias;
endmodule

interface MidIfc#(numeric type w);
   method Bit#(TAdd#(w, TAdd#(w, 1))) callA(Bit#(w) x, Bit#(TAdd#(w, 1)) y);
   method Bit#(TAdd#(TMul#(2, w), TMax#(w, 4))) callB(Bit#(TMul#(2, w)) x, Bit#(TMax#(w, 4)) y);
   method Bit#(32) ceilHalf();
   method Bit#(32) logWidth();
   method Bit#(32) expTwo();
endinterface

(* synthesize *)
module mkMid (MidIfc#(w));
   LeafIfc#(w, TAdd#(w, 1))            leafA <- mkLeaf(fromInteger(valueOf(w)));
   LeafIfc#(TMul#(2, w), TMax#(w, 4))  leafB <- mkLeaf(3);

   method Bit#(TAdd#(w, TAdd#(w, 1))) callA(Bit#(w) x, Bit#(TAdd#(w, 1)) y) =
      leafA.combine(x, y);
   method Bit#(TAdd#(TMul#(2, w), TMax#(w, 4))) callB(Bit#(TMul#(2, w)) x, Bit#(TMax#(w, 4)) y) =
      leafB.combine(x, y);
   method Bit#(32) ceilHalf() = fromInteger(valueOf(TDiv#(w, 2)));
   method Bit#(32) logWidth() = fromInteger(valueOf(TLog#(w)));
   method Bit#(32) expTwo()   = fromInteger(valueOf(TExp#(3)));
endmodule

(* synthesize *)
module sysMultiParamHierBSV ();
   MidIfc#(1)  m1  <- mkMid;
   MidIfc#(8)  m8  <- mkMid;
   MidIfc#(13) m13 <- mkMid;

   Reg#(Bool) done <- mkReg(False);

   rule run (!done);
      Bool ok = True;

      // w = 1: leafA has n=1, m=2, bias=1; leafB has n=2, m=4, bias=3
      if (m1.callA(1'b0, 2'b10) != {1'b1, 2'b10}) ok = False;
      if (m1.callB(2'd1, 4'hA) != {2'd0, 4'hA}) ok = False; // (1+3) mod 4 = 0
      if (m1.ceilHalf != 32'd1 || m1.logWidth != 32'd0 || m1.expTwo != 32'd8) ok = False;

      // w = 8: leafA has n=8, m=9, bias=8; leafB has n=16, m=8, bias=3
      if (m8.callA(8'd10, 9'h155) != {8'd18, 9'h155}) ok = False;
      if (m8.callB(16'h0100, 8'h7F) != {16'h0103, 8'h7F}) ok = False;
      if (m8.ceilHalf != 32'd4 || m8.logWidth != 32'd3 || m8.expTwo != 32'd8) ok = False;

      // w = 13: ceil(13/2) = 7, clog2(13) = 4
      if (m13.callA(13'd20, 14'd99) != {13'd33, 14'd99}) ok = False;
      if (m13.callB(26'd50, 13'd7) != {26'd53, 13'd7}) ok = False;
      if (m13.ceilHalf != 32'd7 || m13.logWidth != 32'd4 || m13.expTwo != 32'd8) ok = False;

      $display("MultiParamHierBSV: %s", ok ? "PASS" : "FAIL");
      done <= True;
   endrule

   rule finish (done);
      $finish(0);
   endrule
endmodule

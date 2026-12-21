import FIFO::*;

interface StatePrimsIfc#(numeric type w);
   method Action writeRegs(Bit#(w) v);
   method Bit#(w) readR0();
   method Bit#(w) readR10();
   method Bit#(w) readRW();
   method Bit#(w) readRU();
   method Bit#(w) readRA();
   method Action enqF1(Bit#(w) v);
   method ActionValue#(Bit#(w)) deqF1();
   method Action enqF2(Bit#(w) v);
   method ActionValue#(Bit#(w)) deqF2();
   method Action setWires(Bit#(w) v);
   method Maybe#(Bit#(w)) getRW();
   method Bit#(w) getBW();
   method Action writeCReg0(Bit#(w) v);
   method Bit#(w) readCReg1();
endinterface

(* synthesize *)
module mkStatePrims (StatePrimsIfc#(w));
   Reg#(Bit#(w)) r0  <- mkReg(0);
   Reg#(Bit#(w)) r10 <- mkReg(10);
   Reg#(Bit#(w)) rw  <- mkReg(fromInteger(valueOf(w)));
   Reg#(Bit#(w)) ru  <- mkRegU;
   Reg#(Bit#(w)) ra  <- mkRegA(0);
   FIFO#(Bit#(w)) f1 <- mkFIFO1;
   FIFO#(Bit#(w)) f2 <- mkFIFO;
   RWire#(Bit#(w)) w1 <- mkRWire;
   Wire#(Bit#(w)) bw <- mkBypassWire;
   Reg#(Bit#(w)) cr[2] <- mkCReg(2, 0);

   method Action writeRegs(Bit#(w) v);
      r0  <= v;
      r10 <= v + 1;
      rw  <= v + 2;
      ru  <= v;
      ra  <= v;
   endmethod
   method Bit#(w) readR0()  = r0;
   method Bit#(w) readR10() = r10;
   method Bit#(w) readRW()  = rw;
   method Bit#(w) readRU()  = ru;
   method Bit#(w) readRA()  = ra;

   method Action enqF1(Bit#(w) v) = f1.enq(v);
   method ActionValue#(Bit#(w)) deqF1();
      let v = f1.first;
      f1.deq;
      return v;
   endmethod

   method Action enqF2(Bit#(w) v) = f2.enq(v);
   method ActionValue#(Bit#(w)) deqF2();
      let v = f2.first;
      f2.deq;
      return v;
   endmethod

   method Action setWires(Bit#(w) v);
      w1.wset(v);
      bw <= v;
   endmethod
   method Maybe#(Bit#(w)) getRW() = w1.wget;
   method Bit#(w) getBW() = bw;

   method Action writeCReg0(Bit#(w) v);
      cr[0] <= v;
   endmethod
   method Bit#(w) readCReg1() = cr[1];
endmodule

(* synthesize *)
module sysStatePrimsBSV ();
   StatePrimsIfc#(1)  s1  <- mkStatePrims;
   StatePrimsIfc#(8)  s8  <- mkStatePrims;
   StatePrimsIfc#(32) s32 <- mkStatePrims;

   Reg#(Bit#(4)) step <- mkReg(0);
   Reg#(Bool)    ok   <- mkReg(True);

   rule driveBypass;
      s1.setWires(1'b1);
      s8.setWires(8'h55);
      s32.setWires(32'hCAFEBABE);
   endrule

   rule step0 (step == 0);
      Bool pass = True;
      // Check reset values (10 mod 2 = 0, valueOf(w))
      if (s1.readR0 != 1'b0 || s1.readR10 != 1'b0 || s1.readRW != 1'b1 || s1.readRA != 1'b0) pass = False;
      if (s8.readR0 != 8'd0 || s8.readR10 != 8'd10 || s8.readRW != 8'd8 || s8.readRA != 8'd0) pass = False;
      if (s32.readR0 != 32'd0 || s32.readR10 != 32'd10 || s32.readRW != 32'd32 || s32.readRA != 32'd0) pass = False;
      // Check RWire / BypassWire
      if (s1.getRW != tagged Valid 1'b1 || s1.getBW != 1'b1) pass = False;
      if (s8.getRW != tagged Valid 8'h55 || s8.getBW != 8'h55) pass = False;
      if (s32.getRW != tagged Valid 32'hCAFEBABE || s32.getBW != 32'hCAFEBABE) pass = False;
      // Write registers, FIFOs, and CReg port 0
      s1.writeRegs(1'b1);
      s8.writeRegs(8'h20);
      s32.writeRegs(32'h12345678);
      s1.enqF1(1'b1);   s1.enqF2(1'b0);
      s8.enqF1(8'hA1);  s8.enqF2(8'hB2);
      s32.enqF1(32'h11112222); s32.enqF2(32'h33334444);
      s1.writeCReg0(1'b1);
      s8.writeCReg0(8'h77);
      s32.writeCReg0(32'hDEADBEEF);
      ok <= ok && pass;
      step <= 1;
   endrule

   rule step1 (step == 1);
      let v1_1 <- s1.deqF1;  let v1_2 <- s1.deqF2;
      let v8_1 <- s8.deqF1;  let v8_2 <- s8.deqF2;
      let v32_1 <- s32.deqF1; let v32_2 <- s32.deqF2;
      Bool pass = True;
      if (s1.readR0 != 1'b1 || s1.readR10 != 1'b0 || s1.readRW != 1'b1 || s1.readRU != 1'b1 || s1.readRA != 1'b1) pass = False;
      if (s8.readR0 != 8'h20 || s8.readR10 != 8'h21 || s8.readRW != 8'h22 || s8.readRU != 8'h20 || s8.readRA != 8'h20) pass = False;
      if (s32.readR0 != 32'h12345678 || s32.readR10 != 32'h12345679 || s32.readRW != 32'h1234567A || s32.readRU != 32'h12345678) pass = False;
      if (v1_1 != 1'b1 || v1_2 != 1'b0) pass = False;
      if (v8_1 != 8'hA1 || v8_2 != 8'hB2) pass = False;
      if (v32_1 != 32'h11112222 || v32_2 != 32'h33334444) pass = False;
      if (s1.readCReg1 != 1'b1 || s8.readCReg1 != 8'h77 || s32.readCReg1 != 32'hDEADBEEF) pass = False;
      $display("StatePrimsBSV: %s", (ok && pass) ? "PASS" : "FAIL");
      step <= 2;
   endrule

   rule finish (step == 2);
      $finish(0);
   endrule
endmodule

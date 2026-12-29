// Regression test for BRAM_Compat.bsv schedule annotations:
// put (and a_put, b_put) are single-port actions and must conflict with
// themselves across vBRAM1, vBRAM2 (ports A and B), and vBRAM1BE (matching
// BRAMCore.bsv), while vBRAM2 port A and port B remain CF with each other.

import BRAM_Compat::*;

(* synthesize *)
module sysBRAMCompatSchedule(Empty);
   Clock clk <- exposeCurrentClock;
   Reset rst <- exposeCurrentReset;

   BRAM_PORT#(Bit#(4), Bit#(8)) b1 <- vBRAM1(False);
   BRAM_DUAL_PORT#(Bit#(4), Bit#(8)) b2 <- vBRAM2(False, clk, rst, clk, rst);
   BRAM_PORT_BE#(Bit#(4), Bit#(16), 2) b3 <- vBRAM1BE(False);

   Reg#(Bool) w1a <- mkReg(False);
   Reg#(Bool) w1b <- mkReg(False);
   Reg#(Bool) w2a1 <- mkReg(False);
   Reg#(Bool) w2a2 <- mkReg(False);
   Reg#(Bool) w2b1 <- mkReg(False);
   Reg#(Bool) w2b2 <- mkReg(False);
   Reg#(Bool) w3a <- mkReg(False);
   Reg#(Bool) w3b <- mkReg(False);
   Reg#(UInt#(4)) cyc <- mkReg(0);

   rule write1a (!w1a);
      b1.put(True, 4'd0, 8'd42);
      w1a <= True;
   endrule

   rule write1b (!w1b);
      b1.put(True, 4'd1, 8'd99);
      w1b <= True;
   endrule

   rule write2a1 (!w2a1);
      b2.a.put(True, 4'd0, 8'd11);
      w2a1 <= True;
   endrule

   rule write2a2 (!w2a2);
      b2.a.put(True, 4'd1, 8'd22);
      w2a2 <= True;
   endrule

   rule write2b1 (!w2b1);
      b2.b.put(True, 4'd2, 8'd33);
      w2b1 <= True;
   endrule

   rule write2b2 (!w2b2);
      b2.b.put(True, 4'd3, 8'd44);
      w2b2 <= True;
   endrule

   rule write3a (!w3a);
      b3.put(2'b11, 4'd0, 16'h1234);
      w3a <= True;
   endrule

   rule write3b (!w3b);
      b3.put(2'b11, 4'd1, 16'h5678);
      w3b <= True;
   endrule

   rule read_and_check (w1a && w1b && w2a1 && w2a2 && w2b1 && w2b2 && w3a && w3b);
      cyc <= cyc + 1;
      if (cyc == 0) begin
         b1.put(False, 4'd0, 8'd0);
         b2.a.put(False, 4'd0, 8'd0);
         b2.b.put(False, 4'd2, 8'd0);
         b3.put(2'b00, 4'd0, 16'h0);
      end
      else if (cyc == 1) begin
         $display("first: b1=%0d b2a=%0d b2b=%0d b3=%0h",
                  b1.read, b2.a.read, b2.b.read, b3.read);
         b1.put(False, 4'd1, 8'd0);
         b2.a.put(False, 4'd1, 8'd0);
         b2.b.put(False, 4'd3, 8'd0);
         b3.put(2'b00, 4'd1, 16'h0);
      end
      else if (cyc == 2) begin
         $display("second: b1=%0d b2a=%0d b2b=%0d b3=%0h",
                  b1.read, b2.a.read, b2.b.read, b3.read);
         $finish(0);
      end
   endrule
endmodule

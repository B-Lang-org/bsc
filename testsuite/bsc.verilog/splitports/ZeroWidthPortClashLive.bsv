// Regression test verifying that a dropped Bit#(0) method port can share
// its name with a real argument of another method, and that the real port
// is still connected: the dropped argument a.x with the argument b.y, and
// the dropped result of d_z with the argument d.z.
interface ClashLiveIfc;
   method Action a(Bit#(0) x);
   (* prefix = "" *)
   method Action b((* port = "a_x" *) Bit#(8) y);
   method Bit#(8) getR;
   method Bit#(0) d_z;
   method Action d(Bit#(8) z);
   method Bit#(8) getQ;
endinterface

(* synthesize *)
module mkZeroWidthClashLive(ClashLiveIfc);
   Reg#(Bit#(8)) r <- mkReg(0);
   Reg#(Bit#(8)) q <- mkReg(0);
   method Action a(Bit#(0) x);
      r <= r + 1;
   endmethod
   method Action b(Bit#(8) y);
      r <= y;
   endmethod
   method Bit#(8) getR = r;
   method Bit#(0) d_z = 0;
   method Action d(Bit#(8) z);
      q <= z;
   endmethod
   method Bit#(8) getQ = q;
endmodule

(* synthesize *)
module sysZeroWidthPortClashLive();
   ClashLiveIfc c <- mkZeroWidthClashLive;
   Reg#(Bit#(3)) step <- mkReg(0);
   rule r0 (step == 0);
      c.b(8'h42);
      c.d(8'h37);
      step <= 1;
   endrule
   rule r1 (step == 1);
      c.a(0);
      step <= 2;
   endrule
   rule r2 (step == 2);
      $display("r=%02h q=%02h d_z=%0d", c.getR, c.getQ, c.d_z);
      $finish(0);
   endrule
endmodule

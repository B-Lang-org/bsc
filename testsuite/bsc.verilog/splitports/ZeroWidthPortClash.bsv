// Regression test verifying that dropped concrete Bit#(0) method argument and
// result ports do not trigger port-name clash (G0055), Verilog keyword (G0105),
// or clock-port clash (G0107) errors, and simulate cleanly when instantiated.

interface ClashIfcA;
   method Action put(Bit#(0) x);
   method Bit#(8) put_x;
endinterface

(* synthesize *)
module mkZeroWidthClashA(ClashIfcA);
   Reg#(Bit#(8)) r <- mkReg(0);
   method Action put(Bit#(0) x);
      r <= r + 1;
   endmethod
   method Bit#(8) put_x = r;
endmodule

interface ClashIfcB;
   (* prefix = "" *)
   method Action put((* port = "CLK" *) Bit#(0) z, Bit#(8) v);
   method Action putKw((* port = "wire" *) Bit#(0) z, Bit#(8) v);
   (* result = "reg" *) method Bit#(0) getZ;
   (* result = "x" *)   method Bit#(0) getZ2;
   (* result = "x" *)   method Bit#(8) getX;
   method Action a(Bit#(0) x);
   (* prefix = "" *)
   method Action b((* port = "a_x" *) Bit#(TLog#(1)) y);
endinterface

(* synthesize *)
module mkZeroWidthClashB(ClashIfcB);
   Reg#(Bit#(8)) r <- mkReg(0);
   method Action put(Bit#(0) z, Bit#(8) v);
      r <= v;
   endmethod
   method Action putKw(Bit#(0) z, Bit#(8) v);
      r <= v;
   endmethod
   method Bit#(0) getZ  = 0;
   method Bit#(0) getZ2 = 0;
   method Bit#(8) getX  = r;
   method Action a(Bit#(0) x);
      r <= r + 1;
   endmethod
   method Action b(Bit#(TLog#(1)) y);
      r <= r + 2;
   endmethod
endmodule

(* synthesize *)
module sysZeroWidthPortClash();
   ClashIfcA ca <- mkZeroWidthClashA;
   ClashIfcB cb <- mkZeroWidthClashB;
   Reg#(Bit#(3)) step <- mkReg(0);

   rule r0 (step == 0);
      ca.put(0);
      cb.put(0, 8'h42);
      step <= 1;
   endrule

   rule r1 (step == 1);
      cb.putKw(0, 8'h55);
      step <= 2;
   endrule

   rule r2 (step == 2);
      cb.a(0);
      step <= 3;
   endrule

   rule r3 (step == 3);
      cb.b(0);
      $display("s3: a=%02h b=%02h gz=%0d gz2=%0d", ca.put_x, cb.getX, cb.getZ, cb.getZ2);
      step <= 4;
   endrule

   rule r4 (step == 4);
      $display("s4: a=%02h b=%02h", ca.put_x, cb.getX);
      $finish(0);
   endrule
endmodule

// Submodules with an interface, and designs that use them

interface ReuseSubIfc;
   method Action put(Bit#(8) x);
   method Bit#(8) get;
endinterface

(* synthesize *)
module mkReuseSub (ReuseSubIfc);
   Reg#(Bit#(8)) r <- mkReg(0);
   Reg#(Bit#(8)) cnt <- mkReg(0);

   rule tick (cnt < 10);
      cnt <= cnt + 1;
   endrule

   method Action put(Bit#(8) x);
      r <= x + cnt;
   endmethod

   method get = r;
endmodule

(* synthesize *)
module mkReuseTop (Empty);
   ReuseSubIfc m <- mkReuseSub;
   Reg#(Bit#(8)) n <- mkReg(0);

   rule drive;
      m.put(n);
      n <= n + 1;
   endrule

   rule done (n == 5);
      $display("get = %0d", m.get);
      $finish(0);
   endrule
endmodule

// A module with a parameter, a port argument and an ActionValue method

interface ReuseParamIfc;
   method ActionValue#(Bit#(8)) take;
endinterface

(* synthesize *)
module mkReuseParam #(parameter Bit#(8) start, Bit#(8) step) (ReuseParamIfc);
   Reg#(Bit#(8)) v <- mkReg(start);

   method ActionValue#(Bit#(8)) take;
      v <= v + step;
      return v;
   endmethod
endmodule

(* synthesize *)
module mkReuseParamTop (Empty);
   ReuseParamIfc p <- mkReuseParam(3, 2);
   Reg#(Bit#(8)) n <- mkReg(0);

   rule drive;
      let x <- p.take;
      n <= n + 1;
      if (n == 4) begin
         $display("take = %0d", x);
         $finish(0);
      end
   endrule
endmodule

// A method whose enable selects an arm of a data mux, in a hierarchy
// simulated on both backends.
//
// The method "go" calls an always-enabled method of a submodule and
// sets a wire which two rules also set, so the wire's data mux has
// three arms and the method's enable is the selector of one of them.
// The enable must not be deduced "inhigh" from the always-enabled call
// alone: the instantiating module leaves an "inhigh" enable
// unconnected, and the mux would then never select the method's data
// in the generated Verilog.

interface EnMux_Sub;
   (* always_enabled *)
   method Action tick;
endinterface

(* synthesize *)
module mkAPkgProps_EnMux_Sub (EnMux_Sub);
   Reg#(Bit#(8)) r <- mkReg(0);

   method Action tick;
      r <= r + 1;
   endmethod
endmodule

interface EnMux_Mid;
   method Action go(Bit#(8) x);
   method Bit#(8) out;
endinterface

(* synthesize *)
module mkAPkgProps_EnMux_Mid #(Bool c2, Bool c3, Bit#(8) d2, Bit#(8) d3)
                             (EnMux_Mid);
   EnMux_Sub s <- mkAPkgProps_EnMux_Sub;
   RWire#(Bit#(8)) w <- mkRWireSBR;

   rule r2 (c2);
      w.wset(d2);
   endrule

   rule r3 (c3);
      w.wset(d3);
   endrule

   method Action go(Bit#(8) x);
      s.tick;
      w.wset(x);
   endmethod

   method out = validValue(w.wget);
endmodule

interface EnMux_Top;
   method Bit#(8) out;
endinterface

(* synthesize *)
module mkAPkgProps_EnMux_Top #(Bool c2, Bool c3, Bit#(8) d2, Bit#(8) d3)
                             (EnMux_Top);
   EnMux_Mid m <- mkAPkgProps_EnMux_Mid(c2, c3, d2, d3);
   Reg#(Bit#(8)) k <- mkReg(0);

   rule drive;
      m.go(k);
      k <= k + 1;
   endrule

   method out = m.out;
endmodule

(* synthesize *)
module sysAPkgProps_EnMux (Empty);
   EnMux_Top top <- mkAPkgProps_EnMux_Top(False, False, 8'h22, 8'h33);
   Reg#(Bit#(4)) n <- mkReg(0);

   rule show;
      $display("out = %h", top.out);
      n <= n + 1;
      if (n == 4) $finish(0);
   endrule
endmodule

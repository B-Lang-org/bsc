// Names that end in "_AlwaysEnabled", the string that bsc appends to the
// name of an always-high enable port of an instance: a method, a result
// port, an argument port of a submodule and a rule.  Their signals are
// driven like any other.  The always_enabled method is the control: its
// enable port does not exist.

interface AlwaysEnabledNames_Ifc;
   method Bit#(8) value_AlwaysEnabled;
   (* result = "twice_AlwaysEnabled" *)
   method Bit#(8) twice;
   method Action put((* port = "d_AlwaysEnabled" *) Bit#(8) x);
   (* always_enabled *)
   method Action tick(Bit#(8) y);
endinterface

(* synthesize *)
module mkAlwaysEnabledNames_Sub(AlwaysEnabledNames_Ifc);
   Reg#(Bit#(8)) r <- mkReg(1);
   Reg#(Bit#(8)) t <- mkReg(0);

   method value_AlwaysEnabled = r + t;
   method twice = 2 * r;
   method Action put(Bit#(8) x);
      r <= x;
   endmethod
   method Action tick(Bit#(8) y);
      t <= y;
   endmethod
endmodule

(* synthesize *)
module sysAlwaysEnabledNames(Empty);
   AlwaysEnabledNames_Ifc s <- mkAlwaysEnabledNames_Sub;
   Reg#(Bit#(8)) n <- mkReg(0);

   rule count_AlwaysEnabled (n < 5);
      n <= n + 1;
      s.put(n + 10);
   endrule

   rule feed;
      s.tick(100 + n);
   endrule

   rule show;
      $display("%d: %d %d", n, s.value_AlwaysEnabled, s.twice);
   endrule

   rule done (n == 5);
      $finish(0);
   endrule
endmodule

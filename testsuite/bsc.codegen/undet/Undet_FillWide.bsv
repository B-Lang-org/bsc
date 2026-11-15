// Under -split-undetermined-vals: values wider than 64 bits, a zero-width
// member, and a tag that is the result of an ActionValue method.  The test
// prints only bits that the source determines, so the output is the same
// with and without the flag.

typedef union tagged {
   void     None;
   Bit#(0)  Unit;
   Bit#(8)  Small;
   Bit#(72) Big;
} WideU deriving (Bits, Eq);

interface FillWide;
   method WideU mk(Bit#(2) k, Bit#(72) x);
   method WideU keepBig(WideU a);
   method WideU orNone(Bool c, WideU a);
endinterface

(* synthesize *)
module mkUndet_FillWide(FillWide);
   // every arm but Big is padded
   method WideU mk(Bit#(2) k, Bit#(72) x);
      case (k)
         0: return tagged None;
         1: return tagged Unit 0;
         2: return tagged Small (x[7:0]);
         default: return tagged Big x;
      endcase
   endmethod
   // decode and encode again: Small becomes None, the rest is unchanged
   method WideU keepBig(WideU a);
      case (a) matches
         tagged None: return tagged None;
         tagged Unit .*: return tagged Unit 0;
         tagged Small .*: return tagged None;
         tagged Big .b: return tagged Big b;
      endcase
   endmethod
   method WideU orNone(Bool c, WideU a) = c ? tagged None : a;
endmodule

interface FillWideSrc;
   method ActionValue#(Bit#(2)) getTag;
endinterface

(* synthesize *)
module mkUndet_FillWideSrc(FillWideSrc);
   Reg#(Bit#(2)) t <- mkReg(0);
   method ActionValue#(Bit#(2)) getTag;
      t <= t + 1;
      return t;
   endmethod
endmodule

(* synthesize *)
module sysUndet_FillWide(Empty);
   FillWide dut <- mkUndet_FillWide;
   FillWideSrc src <- mkUndet_FillWideSrc;
   Reg#(Bit#(7)) i <- mkReg(0);
   Reg#(Bit#(74)) r1 <- mkReg(0);
   Reg#(Bit#(74)) r2 <- mkReg(0);

   function Action show(String s, WideU w);
      action
         case (w) matches
            tagged None: $display("%s None", s);
            tagged Unit .*: $display("%s Unit", s);
            tagged Small .v: $display("%s Small %h", s, v);
            tagged Big .v: $display("%s Big %h", s, v);
         endcase
      endaction
   endfunction

   rule step;
      Bit#(72) x = {i, ~i, i, 8'hA5, ~i, i, 8'h3C, i, ~i, i};
      WideU a = dut.mk(i[1:0], x);
      $display("%d", i);
      show(" mk", a);
      show(" keepBig", dut.keepBig(a));
      show(" orNone", dut.orNone(i[2] == 1, a));
      // the payload of r1 is determined unless its tag is 2'b01,
      // and that of r2 unless its tag is 2'b10
      $display(" r1 %b %h", r1[73:72], (r1[73:72] == 2'b01) ? 0 : r1[71:0]);
      $display(" r2 %b %h", r2[73:72], (r2[73:72] == 2'b10) ? 0 : r2[71:0]);
      if (i[3] == 1) begin
         // a tag from an ActionValue method, encoded again next to a
         // payload that can be filled (in the then-arm and in the else-arm)
         let t <- src.getTag;
         r1 <= (t[1] == 0 && t[0] == 1) ? {2'b01, ?} : {t, x};
         r2 <= (t[1] == 0 || t[0] == 1) ? {t, x} : {2'b10, ?};
      end
      if (i == 23) $finish(0);
      i <= i + 1;
   endrule
endmodule

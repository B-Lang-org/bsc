// Static-only elaboration constructs (Module, Rules, Clock, Reset) conditioned
// on a symbolic Integer comparison must be rejected cleanly (G0013), and so
// must a loop whose bound is a size parameter (G0129).

interface PlainWIfc#(numeric type w);
   method Bit#(w) get;
endinterface

module mkBadSymModIf(PlainWIfc#(w)) provisos (Add#(1, _w, w));
   Reg#(Bit#(w)) rg <- (valueOf(w) > 8) ? mkReg(1) : mkReg(0);
   method get = rg;
endmodule

module mkBadSymRulesIf(PlainWIfc#(w)) provisos (Add#(1, _w, w));
   Reg#(Bit#(w)) rg <- mkReg(0);
   Rules r1 = rules rule a; rg <= rg + 1; endrule endrules;
   Rules r2 = rules rule b; rg <= rg + 2; endrule endrules;
   addRules((valueOf(w) > 8) ? r1 : r2);
   method get = rg;
endmodule

module mkBadSymLoop(PlainWIfc#(w)) provisos (Add#(1, _w, w));
   Integer acc = 0;
   for (Integer i = 0; i < valueOf(w); i = i + 1)
      acc = acc + i;
   method Bit#(w) get = fromInteger(acc);
endmodule

module mkBadSymClockIf#(Clock c1, Clock c2)(PlainWIfc#(w)) provisos (Add#(1, _w, w));
   Clock c = (valueOf(w) > 8) ? c1 : c2;
   Reg#(Bit#(w)) rg <- mkRegU(clocked_by c);
   method get = 0;
endmodule

module mkBadSymResetIf#(Reset r1, Reset r2)(PlainWIfc#(w)) provisos (Add#(1, _w, w));
   Reset r = (valueOf(w) > 8) ? r1 : r2;
   Reg#(Bit#(w)) rg <- mkReg(0, reset_by r);
   method get = rg;
endmodule

module mkBadSymFuncLoop(PlainWIfc#(w)) provisos (Add#(1, _w, w));
   function Integer sumTo();
      Integer i = 0;
      Integer a = 0;
      while (i < valueOf(w)) begin
         a = a + i;
         i = i + 1;
      end
      return a;
   endfunction
   method Bit#(w) get = fromInteger(sumTo());
endmodule

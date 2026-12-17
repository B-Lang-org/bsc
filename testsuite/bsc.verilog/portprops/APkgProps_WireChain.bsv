// Long chains of wires, each set by two exclusive rules with the value
// of the previous wire.  The deduction follows each wire once.  (If
// both setters of every wire were followed separately, the work would
// double at each stage, and chains of this length would not finish.)
//  - in mkWireChainShared, the two rules make the same call, which is
//    one use of the wire: a direct connection, and "c" is "unused"
//  - in mkWireChainAgree, the two calls differ (one reads a copy of
//    the previous wire) but carry the same value, so "out" is still
//    "reg"; the calls are two arms of a data mux, so "c" is used

import Vector::*;

interface WireChain;
   method Bit#(8) out();
endinterface

(* synthesize *)
module mkWireChainShared #(Bool c) (WireChain);
   Reg#(Bit#(8)) r <- mkReg(0);
   Vector#(40, RWire#(Bit#(8))) ws <- replicateM(mkRWire);

   rule first;
      ws[0].wset(r);
   endrule

   for (Integer i = 1; i < 40; i = i + 1) begin
      rule a (c);
         ws[i].wset(validValue(ws[i-1].wget));
      endrule

      rule b (!c);
         ws[i].wset(validValue(ws[i-1].wget));
      endrule
   end

   method out = validValue(ws[39].wget);
endmodule

(* synthesize *)
module mkWireChainAgree #(Bool c) (WireChain);
   Reg#(Bit#(8)) r <- mkReg(0);
   Vector#(40, RWire#(Bit#(8))) ws <- replicateM(mkRWire);
   Vector#(40, RWire#(Bit#(8))) vs <- replicateM(mkRWire);

   rule first;
      ws[0].wset(r);
   endrule

   for (Integer i = 1; i < 40; i = i + 1) begin
      rule copy;
         vs[i-1].wset(validValue(ws[i-1].wget));
      endrule

      rule a (c);
         ws[i].wset(validValue(ws[i-1].wget));
      endrule

      rule b (!c);
         ws[i].wset(validValue(vs[i-1].wget));
      endrule
   end

   method out = validValue(ws[39].wget);
endmodule

// The selectors of the argument mux of a VALUE method are uses.  The
// rules below are exclusive and share the one port of the lookup, so
// their arguments are muxed, selecting on each rule's WILL_FIRE.  A
// rule's only other effect is a $display, so its condition input
// reaches hardware only as a selector of that mux:
//  - in mkVMuxSel3 (three arms), every selector is in the netlist, and
//    no condition input is "unused"
//  - in mkVMuxSel2 (two arms), the mux optimization absorbs the
//    selector of the last arm into the don't-care default, which only
//    getIOProps reports ("c2" is "unused" there)

interface VMuxSelLookup;
   method Bit#(8) get(Bit#(2) i);
endinterface

(* synthesize *)
module mkVMuxSelLookup (VMuxSelLookup);
   Reg#(Bit#(32)) tab <- mkRegU;
   method Bit#(8) get(Bit#(2) i);
      return truncate(tab >> {i, 3'b000});
   endmethod
endmodule

(* synthesize *)
module mkVMuxSel3 #(Bool c1, Bool c2, Bool c3,
                    Bit#(2) a1, Bit#(2) a2, Bit#(2) a3) (Empty);
   VMuxSelLookup sub <- mkVMuxSelLookup;
   Reg#(Bit#(2)) s <- mkReg(0);

   rule step;
      s <= s + 1;
   endrule

   rule r1 (s == 0 && c1);
      $display("%h", sub.get(a1));
   endrule

   rule r2 (s == 1 && c2);
      $display("%h", sub.get(a2));
   endrule

   rule r3 (s == 2 && c3);
      $display("%h", sub.get(a3));
   endrule
endmodule

(* synthesize *)
module mkVMuxSel2 #(Bool c1, Bool c2, Bit#(2) a1, Bit#(2) a2) (Empty);
   VMuxSelLookup sub <- mkVMuxSelLookup;
   Reg#(Bit#(2)) s <- mkReg(0);

   rule step;
      s <= s + 1;
   endrule

   rule r1 (s == 0 && c1);
      $display("%h", sub.get(a1));
   endrule

   rule r2 (s == 1 && c2);
      $display("%h", sub.get(a2));
   endrule
endmodule

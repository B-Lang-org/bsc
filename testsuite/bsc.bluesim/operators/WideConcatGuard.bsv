interface WideConcatGuardSub;
   (* always_enabled *)
   method ActionValue#(Bit#(160)) get(Bit#(48) a, Bit#(40) b, Bit#(72) c);
endinterface

// The method is always enabled but still has a ready signal, so the
// generated code assigns the result under a check of that signal.
(* synthesize *)
module mkWideConcatGuardSub(WideConcatGuardSub);
   method ActionValue#(Bit#(160)) get(Bit#(48) a, Bit#(40) b, Bit#(72) c);
      return {a, b, c};
   endmethod
endmodule

(* synthesize *)
module sysWideConcatGuard();
   WideConcatGuardSub sub <- mkWideConcatGuardSub;
   Reg#(Bit#(8)) cycle <- mkReg(0);

   rule test;
      Bit#(48) a = 48'h0123456789ab + zeroExtend(cycle);
      Bit#(40) b = 40'hcdef012345 + zeroExtend(cycle);
      Bit#(72) c = 72'h6789abcdef0123456f + zeroExtend(cycle);
      let v <- sub.get(a, b, c);
      $display("%h", v);
      cycle <= cycle + 1;
      if (cycle == 3) $finish(0);
   endrule
endmodule

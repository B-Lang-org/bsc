typedef struct { Bit#(8) val; Bit#(4) tag; } S deriving (Bits);

interface Ifc;
   method Bool structLit;
   method Bool taggedLit;
   method Bool plainLit;
   method Action step;
endinterface

// literal patterns in the implicit conditions of methods
(* synthesize *)
module mkMethodCondLitPatternSub(Ifc);
   Reg#(Bit#(4)) n <- mkReg(0);
   S s = S { val: 5, tag: n };
   Maybe#(Bit#(4)) m = tagged Valid n;

   method Bool structLit if (s matches S { val: .v, tag: 3 } &&& v == 5);
      return True;
   endmethod
   method Bool taggedLit if (m matches tagged Valid 2);
      return True;
   endmethod
   method Bool plainLit if (n matches 1);
      return True;
   endmethod
   method Action step;
      n <= n + 1;
   endmethod
endmodule

(* synthesize *)
module sysMethodCondLitPattern(Empty);
   Ifc sub <- mkMethodCondLitPatternSub;
   Reg#(Bit#(4)) c <- mkReg(0);

   rule tick;
      sub.step;
      c <= c + 1;
      if (c == 5) $finish(0);
   endrule
   rule showStruct (sub.structLit);
      $display("%0d structLit", c);
   endrule
   rule showTagged (sub.taggedLit);
      $display("%0d taggedLit", c);
   endrule
   rule showPlain (sub.plainLit);
      $display("%0d plainLit", c);
   endrule
endmodule

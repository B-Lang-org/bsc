import FixedPoint :: *;

// Real literal patterns at a hardware type.  FixedPoint#(4,4) has a
// RealLiteral instance: 1.5 is 8'h18 and -2.25 is 8'hDC.  The patterns
// become comparisons with those two constants, as the == form does.

interface Ifc;
   method Bit#(2) arm(FixedPoint#(4,4) x);
   method Bit#(2) armEq(FixedPoint#(4,4) x);
endinterface

(* synthesize *)
module sysPatternRealFixedPoint(Ifc);
   method Bit#(2) arm(FixedPoint#(4,4) x);
      case (x) matches
         1.5: return 0;
         -2.25: return 1;
         default: return 2;
      endcase
   endmethod

   method Bit#(2) armEq(FixedPoint#(4,4) x);
      if (x == 1.5)
         return 0;
      else if (x == -2.25)
         return 1;
      else
         return 2;
   endmethod
endmodule

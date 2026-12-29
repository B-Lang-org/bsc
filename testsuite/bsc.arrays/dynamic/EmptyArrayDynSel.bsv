import Vector::*;

// A dynamic selection from an array with no element.  Every index is out
// of range, so the value is unspecified, but the design is legal.

(* synthesize *)
module sysEmptyArrayDynSel ();
   Reg#(Bit#(3)) c <- mkReg(0);
   Reg#(Bit#(8)) sink <- mkReg(0);

   Vector#(0, Bit#(8)) v0 = nil;
   Bit#(8) a2[2] = {8'h10, 8'h11};

   // an array that is empty in one arm of a conditional
   Array#(Bit#(8)) t = (c[2] == 1) ? vectorToArray(v0) : a2;

   // an update of the empty vector, selected below
   Vector#(0, Bit#(8)) u0 = v0;
   u0[c[1:0]] = 8'h77;

   rule step;
      c <= c + 1;
      // only a selection that is in range has a specified value
      if (c[2] == 0 && c[1] == 0)
         $display("%d %h", c, t[c[1:0]]);
      sink <= v0[c[1:0]] ^ u0[c[1:0]] ^ t[c[1:0]];
      if (c == 7) $finish(0);
   endrule
endmodule

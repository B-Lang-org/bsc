// A selection whose index is wider than 64 bits.  Bluesim builds a case
// for it; a C++ switch cannot take a selector of more than 64 bits.
import Vector::*;

(* synthesize *)
module sysWideCaseSelector();
   Reg#(Bit#(70)) idx <- mkReg(0);
   function Bit#(8) elem(Integer i) = fromInteger(i) * 8'h11 + 8'h11;
   Vector#(5, Bit#(8)) v = genWith(elem);

   // the low 64 bits of this value are 3, the upper bits are not zero
   Bit#(70) far = 70'h20_0000_0000_0000_0003;

   rule step;
      Bit#(8) viaCase = case (idx)
                           70'd0: 8'hA0;
                           70'd1, 70'd2: 8'hA1;
                           70'h20_0000_0000_0000_0003: 8'hA3;
                           default: 8'hFF;
                        endcase;
      Bit#(8) viaSel = v[idx];
      Vector#(5, Bit#(8)) w = v;
      w[idx] = 8'hEE;
      $display("idx=%h sel=%h case=%h upd=%h", idx, viaSel, viaCase, pack(w));
      if (idx == 5) idx <= far;
      else if (idx == far) $finish(0);
      else idx <= idx + 1;
   endrule
endmodule

import FIFO::*;
typedef enum {EA, EB, EC, ED, EE} E deriving (Bits, Eq);
(* synthesize *)
module mkUndetArmSelectorGuard(Empty);
   FIFO#(Bit#(2)) k <- mkFIFO;
   Reg#(E) e1 <- mkRegU; Reg#(E) o1 <- mkRegU;
   Reg#(Bool) o2 <- mkRegU; Reg#(Bit#(3)) o3 <- mkRegU;
   function E dec(Bit#(2) s) = case (s) 1: e1; endcase;
   rule incase; o1 <= dec(k.first); endrule
   rule cmp;    o2 <= dec(k.first) == ED; endrule
   rule bits;   o3 <= pack(dec(k.first)); endrule
endmodule

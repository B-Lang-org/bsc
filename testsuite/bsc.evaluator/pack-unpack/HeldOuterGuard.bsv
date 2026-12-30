import FIFO::*;
typedef struct { Bit#(4) a; Bit#(4) b; } S deriving (Bits);
(* synthesize *)
module mkHeldOuterGuard(Empty);
   FIFO#(Bool) f <- mkFIFO; FIFO#(Bool) g <- mkFIFO;
   Reg#(Bit#(4)) ra <- mkRegU; Reg#(Bit#(4)) rb <- mkRegU;
   Reg#(Bit#(8)) raw <- mkRegU; Reg#(Bit#(8)) o1 <- mkRegU; Reg#(Bit#(4)) o2 <- mkRegU;
   rule whole; o1 <= when(f.first, pack(S { a: ra, b: rb })); endrule
   rule fld;   S u = when(g.first, unpack(raw)); o2 <= u.a; endrule
endmodule

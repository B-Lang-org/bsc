// Eagerly unfolding unpack on a guarded packed Vector must leave the
// operand's implicit condition inside the heaped bit-vector cell rather
// than hoisting it onto the outer ICLazyArray, so static arrayLength
// queries (such as Vector.map and Vector.foldl) evaluate to a plain
// Integer while element projections still inherit the implicit condition.
import FIFO::*;
import Vector::*;

function Bit#(8) add1(Bit#(8) x) = x + 1;
function Bit#(8) countElem(Bit#(8) acc, Bit#(8) _unused) = acc + 1;

(* synthesize *)
module sysLazyUnpackGuardLength ();
   FIFO#(Bit#(8)) f <- mkFIFO;
   Reg#(Bit#(8)) r <- mkReg(0);
   Reg#(UInt#(2)) idx <- mkReg(0);
   Reg#(Bit#(8)) dst <- mkReg(0);
   Reg#(Bit#(8)) lenReg <- mkReg(0);

   Vector#(4, Bit#(8)) vin = cons(f.first, replicate(r));
   Vector#(4, Bit#(8)) vout = unpack(pack(vin));
   Vector#(4, Bit#(8)) mapped = map(add1, vout);

   rule rl_funnel;
      dst <= mapped[idx];
   endrule

   rule rl_vec_len;
      lenReg <= foldl(countElem, 0, vout);
   endrule
endmodule

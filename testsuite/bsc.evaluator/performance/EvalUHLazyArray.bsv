typedef enum { A, B, C, D } E deriving (Bits, Eq);

// The result is built one bit at a time, so the evaluator holds it as an
// array of bits until a consumer asks for the whole value.
function Bit#(2) swap(Bit#(2) v);
   Bit#(2) x;
   x[0] = v[1];
   x[1] = v[0];
   return x;
endfunction

(* synthesize *)
module sysEvalUHLazyArray();
   Reg#(Bit#(2)) r <- mkReg(0);
   Reg#(E)       s <- mkReg(A);

   rule go;
      s <= primChr(swap(r));
      r <= r + 1;
   endrule
endmodule

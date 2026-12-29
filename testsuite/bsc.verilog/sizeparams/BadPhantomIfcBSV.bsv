// The type synonym drops its numeric parameter, so the module has no n

typedef Empty PhantomIfc#(numeric type n);

(* synthesize *)
module mkBadPhantomIfc(PhantomIfc#(n));
   Reg#(Bit#(n)) r <- mkReg(0);
endmodule

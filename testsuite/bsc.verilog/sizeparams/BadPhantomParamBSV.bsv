typedef struct {
   Bit#(8) x;
} PhantomArg#(numeric type n) deriving (Bits);

(* synthesize *)
module mkBadPhantom#(PhantomArg#(n) p) (Empty);
endmodule

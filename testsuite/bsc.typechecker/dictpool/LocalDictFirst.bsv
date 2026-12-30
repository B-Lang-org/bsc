package LocalDictFirst;

// The module needs Bits#(Bool, 1) many times, and all but the first
// time it already has the dictionary.  Its derivation of
// P#(Maybe#(Bool)) uses that dictionary of the module too, so it cannot
// be recorded.  Neither fact says that the two predicates cannot be
// recorded elsewhere: the first function after the module records
// P#(Maybe#(Bool)) and the second one reuses it.

typeclass P#(type a);
   function Integer p(a x);
endtypeclass

instance P#(Maybe#(a)) provisos (Bits#(a, 1));
   function Integer p(Maybe#(a) x) = 1;
endinstance

(* synthesize *)
module sysLocalDictFirst(Empty);
   Reg#(Bool) r1 <- mkReg(False);
   Reg#(Bool) r2 <- mkReg(False);
   Reg#(Bool) r3 <- mkReg(False);
   Reg#(Bool) r4 <- mkReg(False);
   Reg#(Bool) r5 <- mkReg(False);
   Reg#(Bool) r6 <- mkReg(False);
   Bit#(1) b1 = pack(r1);
   Bit#(1) b2 = pack(r2);
   Bit#(1) b3 = pack(r3);
   Bit#(1) b4 = pack(r4);
   Bit#(1) b5 = pack(r5);
   Bit#(1) b6 = pack(r6);
   Maybe#(Bool) m = tagged Valid r1;
   Integer k = p(m);

   rule go;
      $display("%b %0d", {b1, b2, b3, b4, b5, b6}, k);
      $finish(0);
   endrule
endmodule

function Integer p1(Maybe#(Bool) m) = p(m);

function Integer p2(Maybe#(Bool) m) = p(m);

endpackage

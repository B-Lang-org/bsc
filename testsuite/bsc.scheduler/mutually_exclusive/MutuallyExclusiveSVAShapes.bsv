// More shapes of runtime checks for -sva-runtime-checks

// The check belongs to the first rule of the pair.  That rule uses no
// state with a reset, so neither the check nor its assertion is guarded
// by a reset.
(* synthesize *)
module sysMutuallyExclusiveSVANoReset();
   Reg#(Bit#(4)) r <- mkRegU;
   Reg#(Bit#(4)) s <- mkReg(0);

   (* mutually_exclusive = "a, b" *)
   rule a (r[0] == 0);
      r <= r + 1;
   endrule

   rule b (s[0] == 0);
      s <= s + 3;
   endrule
endmodule

// Three rules in one attribute give a check and an assertion for each pair
(* synthesize *)
module sysMutuallyExclusiveSVAThree();
   Reg#(Bit#(4)) r <- mkReg(0);
   Reg#(Bit#(4)) s <- mkReg(0);
   Reg#(Bit#(4)) t <- mkReg(0);

   (* mutually_exclusive = "a, b, c" *)
   rule a (r[0] == 0);
      r <= r + 1;
   endrule

   rule b (s[0] == 0);
      r <= r + 3;
   endrule

   rule c (t[0] == 0);
      r <= r + 5;
   endrule

   rule tick;
      s <= s + 1;
      t <= t + 3;
   endrule
endmodule

// The condition of rule a is a compound expression that only rule a and
// the check read.  bsc inlines a signal that is used once, and the
// assertion must not count as a second use.
(* synthesize *)
module sysMutuallyExclusiveSVAInline();
   Reg#(Bit#(8)) r <- mkReg(0);
   Reg#(Bit#(8)) s <- mkReg(1);
   Reg#(Bit#(8)) t <- mkReg(2);

   (* mutually_exclusive = "a, b" *)
   rule a ((r + s)[0] == 0);
      r <= r + 1;
   endrule

   rule b ((s - t)[1] == 1);
      s <= s + 3;
   endrule

   rule c;
      t <= t + 1;
   endrule
endmodule

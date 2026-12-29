// Test that a path from one instantiation argument of a submodule to an
// output is not also taken as a path from the other arguments.

interface Ifc;
   method Bool m();
endinterface

// "v" has a path to the output; "held" only feeds a register
(* synthesize *)
module mkPortPathUnrelated_Sub#(Bool held, Bool v) (Ifc);
   Reg#(Bool) r <- mkReg(False);

   rule save;
      r <= held;
   endrule

   method m = v;
endmodule

// The arguments of this module are passed on to the submodule.  Only "v"
// has a path to the output.
(* synthesize *)
module mkPortPathUnrelated_Mid#(Bool held, Bool v) (Ifc);
   Ifc s <- mkPortPathUnrelated_Sub(held, v);

   method m = s.m;
endmodule

// The output is fed back to the argument that has no path, so there is
// no loop.
(* synthesize *)
module sysPortPathUnrelated();
   RWire#(void) rw <- mkRWire;
   let x = isValid (rw.wget);
   Reg#(Bool) c <- mkReg(False);
   Reg#(Bit#(3)) cyc <- mkReg(0);

   Ifc s <- mkPortPathUnrelated_Sub(x, c);

   rule close_loop;
      if (s.m)
         rw.wset(?);
   endrule

   rule tick;
      $display("cyc=%0d c=%b m=%b x=%b", cyc, c, s.m, x);
      c <= !c;
      cyc <= cyc + 1;
      if (cyc == 3) $finish(0);
   endrule
endmodule

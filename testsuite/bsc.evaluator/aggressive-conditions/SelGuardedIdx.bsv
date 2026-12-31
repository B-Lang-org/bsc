// The index of each selection has an implicit condition of its own ("crdy"),
// which is needed whichever element is selected.  The elements have the same
// value, so the selection remains only in the implicit condition of the rule
// or method.

interface Guarded#(type a);
   method a val;
endinterface

function Guarded#(a) guarded(Bool c, a x) =
   (interface Guarded; method a val if (c) = x; endinterface);

interface Ifc;
   method Bit#(8) mval;
   method Bit#(8) marg(Bit#(1) i);
endinterface

(* synthesize *)
module sysSelGuardedIdx (Ifc);
   Reg#(Bool)    crdy <- mkReg(False);
   Reg#(Bit#(1)) idx  <- mkReg(0);
   Reg#(Bool)    rdy0 <- mkReg(False);
   Reg#(Bool)    rdy1 <- mkReg(False);
   Reg#(Bit#(8)) res  <- mkReg(0);

   Guarded#(Bit#(1)) gi = guarded(crdy, idx);
   Guarded#(Bit#(8)) e0 = guarded(rdy0, 5);
   Guarded#(Bit#(8)) e1 = guarded(rdy1, 5);

   function Bit#(8) pick(Bit#(1) i);
      Bit#(8) es[2] = { e0.val, e1.val };
      return es[i];
   endfunction

   rule store;
      res <= pick(gi.val);
   endrule

   method mval = pick(gi.val);
   // a method argument cannot be lifted into the ready signal, so the
   // implicit conditions of the index and of both elements are needed
   method marg(i) = pick(i & gi.val);
endmodule

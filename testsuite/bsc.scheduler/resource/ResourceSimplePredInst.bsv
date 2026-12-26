import RegFile::*;

// Six uses of a port-limited method (RegFile.sub, five ports): one in a
// rule predicate, one in a module instantiation and four in rule bodies.
// With -resource-simple the compiler has to arbitrate, and only an edge
// between two rule-body uses can be dropped.  The edge between the
// predicate use and the instantiation use has no pair of rules, and the
// compiler used to pick it, drop nothing and repeat forever.

(* synthesize *)
module sysResourceSimplePredInst (Empty);
   RegFile#(Bit#(4),Bit#(8)) rf <- mkRegFileFull;
   Reg#(Bool) f <- mkReg(False);
   Reg#(Bit#(8)) x3 <- mkRegU;
   Reg#(Bit#(8)) x4 <- mkRegU;
   Reg#(Bit#(8)) x5 <- mkRegU;
   Reg#(Bit#(8)) x6 <- mkRegU;

   mkResourceSimplePredInst_Sub( rf.sub(2) );

   rule p (rf.sub(1) == 0);
      f <= !f;
   endrule

   rule b3;
      x3 <= rf.sub(3);
   endrule

   rule b4;
      x4 <= rf.sub(4);
   endrule

   rule b5;
      x5 <= rf.sub(5);
   endrule

   rule b6;
      x6 <= rf.sub(6);
   endrule
endmodule

// make a module with an instantiation argument which is dynamic
(* synthesize *)
module mkResourceSimplePredInst_Sub#(Bit#(8) b) ();
   rule r;
      $display(b);
   endrule
endmodule

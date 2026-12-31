import NCSetsChild::*;

// Two methods of one instance used in one rule: accepted when the pair
// is CF or SB, rejected when it is SBR or C.  The pair (m5, m9) is CF in
// one instance and SBR in the other.

(* synthesize *)
module sysNCSetsOneRule ();
   NCMeths ca <- mkNCChildA;
   NCMeths cb <- mkNCChildB;

   Reg#(Bit#(3)) sel <- mkReg(0);

   // accepted
   rule a_cf (sel == 0);
      ca.m5;
      ca.m9;
   endrule

   rule a_sb (sel == 1);
      ca.m9;
      ca.m10;
   endrule

   rule a_cf_with_all (sel == 2);
      ca.m0;
      ca.m11;
   endrule

   // rejected
   rule a_sbr (sel == 3);
      ca.m9;
      ca.m7;
   endrule

   rule a_c (sel == 4);
      ca.m10;
      ca.m11;
   endrule

   rule b_sbr (sel == 5);
      cb.m5;
      cb.m9;
   endrule

   rule b_c (sel == 6);
      cb.m9;
      cb.m6;
   endrule
endmodule

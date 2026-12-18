// Under -split-undetermined-vals, a padded value that is an arm of several
// if-expressions is filled separately in each of them.  Each arm is then a
// separate undetermined value for the scheduler too: two rules whose
// conditions read the filled bits are not found exclusive, and Bluesim and
// Verilog agree.  A def that holds undetermined bits and is not just a
// padded value, such as an if-expression with two padded arms, keeps one
// value where it has more than one reference.

typedef union tagged { void Idle; Bit#(1) Busy; } St deriving (Bits, Eq);

interface FillSharedArm;
   method Bit#(5) one(Bit#(5) x, Bit#(5) z, Bool p);
   method Bit#(5) two(Bit#(5) x, Bit#(5) z, Bool p);
endinterface

(* synthesize *)
module mkUndet_FillSharedArm(FillSharedArm);
   // d3 is used only as an arm of d2, where x[4:3] is 2'b00: d3 is x there
   method Bit#(5) one(Bit#(5) x, Bit#(5) z, Bool p);
      Bit#(5) d3 = (x[2] == 0) ? x : {3'b001, ?};
      Bit#(5) d2 = (x[4:3] != 2'b00) ? z : d3;
      return p ? d2 : z;
   endmethod
   // d3 is also used outside the condition of d2, so it is not x
   method Bit#(5) two(Bit#(5) x, Bit#(5) z, Bool p);
      Bit#(5) d3 = (x[2] == 0) ? x : {3'b001, ?};
      Bit#(5) d2 = (x[4:3] != 2'b00) ? z : d3;
      return p ? d2 : d3;
   endmethod
endmodule

(* synthesize *)
module sysUndet_FillShared(Empty);
   FillSharedArm dut <- mkUndet_FillSharedArm;

   Reg#(Bit#(8)) cnt <- mkReg(0);
   Reg#(Bit#(2)) e1 <- mkReg(0);
   Reg#(Bit#(2)) e2 <- mkReg(0);
   Reg#(Bool) c1 <- mkReg(False);
   Reg#(Bool) c2 <- mkReg(False);
   Reg#(Bool) c3 <- mkReg(False);
   Reg#(Bit#(8)) xa <- mkReg(0);
   Reg#(Bit#(8)) ya <- mkReg(0);
   Reg#(Bit#(8)) xb <- mkReg(0);
   Reg#(Bit#(8)) yb <- mkReg(0);
   Reg#(Bit#(8)) xc <- mkReg(0);
   Reg#(Bit#(8)) yc <- mkReg(0);
   Reg#(Bit#(8)) xd <- mkReg(0);
   Reg#(Bit#(8)) yd <- mkReg(0);

   // one padded value, bound to a name, in two if-expressions
   Bit#(2) v = {1'b0, ?};
   Bit#(2) wa1 = c1 ? v : e1;
   Bit#(2) wa2 = c2 ? v : e2;

   // the same padded value written twice
   Bit#(2) wb1 = c1 ? {1'b0, ?} : e1;
   Bit#(2) wb2 = c2 ? {1'b0, ?} : e2;

   // two constants of a padded type
   St s1 = tagged Idle;
   St s2 = tagged Idle;
   Bit#(2) wc1 = c1 ? pack(s1) : e1;
   Bit#(2) wc2 = c2 ? pack(s2) : e2;

   // an if-expression with two padded arms, in two if-expressions:
   // it has one value, so the conditions of rd1 and rd2 are exclusive
   Bit#(3) m = c3 ? {2'b00, ?} : {1'b1, ?};
   Bit#(3) wd1 = c1 ? m : {1'b0, e1};
   Bit#(3) wd2 = c2 ? m : {1'b0, e2};

   (* descending_urgency = "ra1, ra2" *)
   rule ra1 (c1 && c2 && wa1 == 2'b01);
      xa <= xa + 1;
   endrule
   rule ra2 (c1 && c2 && wa2 == 2'b00);
      xa <= xa + 16;
      ya <= ya + 1;
   endrule

   (* descending_urgency = "rb1, rb2" *)
   rule rb1 (c1 && c2 && wb1 == 2'b01);
      xb <= xb + 1;
   endrule
   rule rb2 (c1 && c2 && wb2 == 2'b00);
      xb <= xb + 16;
      yb <= yb + 1;
   endrule

   (* descending_urgency = "rc1, rc2" *)
   rule rc1 (c1 && c2 && wc1 == 2'b01);
      xc <= xc + 1;
   endrule
   rule rc2 (c1 && c2 && wc2 == 2'b00);
      xc <= xc + 16;
      yc <= yc + 1;
   endrule

   (* descending_urgency = "rd1, rd2" *)
   rule rd1 (c1 && c2 && wd1 == 3'b001);
      xd <= xd + 1;
   endrule
   rule rd2 (c1 && c2 && wd2 == 3'b000);
      xd <= xd + 16;
      yd <= yd + 1;
   endrule

   rule show;
      Bit#(5) x = cnt[4:0];
      Bool p = cnt[5] == 1;
      Bit#(5) z = ~x;
      if (cnt < 64)
         $display("%b %b  %b %b", x, p, dut.one(x, z, p), dut.two(x, z, p));
      if (cnt[3:0] == 2)
         $display("%d  a %d %d  b %d %d  c %d %d  d %d %d",
                  cnt, xa, ya, xb, yb, xc, yc, xd, yd);
   endrule

   rule tick;
      cnt <= cnt + 1;
      e1 <= cnt[1:0];
      e2 <= cnt[3:2];
      c1 <= cnt[4] == 1;
      c2 <= cnt[5] == 1;
      c3 <= cnt[6] == 1;
      if (cnt == 130) $finish(0);
   endrule
endmodule

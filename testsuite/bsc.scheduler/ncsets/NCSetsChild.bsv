// Two imported modules with the same twelve method names and different
// schedule annotations.  Each has CF, SB, SBR and C pairs, SB and SBR
// also from a later to an earlier method, and CF, SBR and C on single
// methods.  In A, m0 is CF with every method and m11 conflicts with
// every method but m0; in B it is the other way round.

interface NCMeths;
   method Action m0();
   method Action m1();
   method Action m2();
   method Action m3();
   method Action m4();
   method Action m5();
   method Action m6();
   method Action m7();
   method Action m8();
   method Action m9();
   method Action m10();
   method Action m11();
endinterface

import "BVI" NCChildA =
module mkNCChildA (NCMeths);
   method m0() enable(EN_m0);
   method m1() enable(EN_m1);
   method m2() enable(EN_m2);
   method m3() enable(EN_m3);
   method m4() enable(EN_m4);
   method m5() enable(EN_m5);
   method m6() enable(EN_m6);
   method m7() enable(EN_m7);
   method m8() enable(EN_m8);
   method m9() enable(EN_m9);
   method m10() enable(EN_m10);
   method m11() enable(EN_m11);
   schedule (m0) CF (m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11);
   schedule (m1) CF (m5, m9);
   schedule (m1) SB (m6);
   schedule (m1) SBR (m1);
   schedule (m1) C (m4, m8, m11);
   schedule (m2) CF (m6, m10);
   schedule (m2) SB (m1, m3, m7);
   schedule (m2) SBR (m4, m8);
   schedule (m2) C (m2, m5, m9, m11);
   schedule (m3) CF (m3, m7);
   schedule (m3) SB (m4, m8);
   schedule (m3) SBR (m1);
   schedule (m3) C (m6, m10, m11);
   schedule (m4) CF (m8);
   schedule (m4) SBR (m4);
   schedule (m4) C (m7, m11);
   schedule (m5) CF (m9);
   schedule (m5) SB (m4, m6, m10);
   schedule (m5) SBR (m3);
   schedule (m5) C (m5, m8, m11);
   schedule (m6) CF (m6, m10);
   schedule (m6) SBR (m4);
   schedule (m6) C (m9, m11);
   schedule (m7) SB (m6, m8);
   schedule (m7) SBR (m1, m5, m7);
   schedule (m7) C (m10, m11);
   schedule (m8) SBR (m6);
   schedule (m8) C (m8, m11);
   schedule (m9) CF (m9);
   schedule (m9) SB (m4, m8, m10);
   schedule (m9) SBR (m3, m7);
   schedule (m9) C (m11);
   schedule (m10) SB (m1);
   schedule (m10) SBR (m4, m8, m10);
   schedule (m10) C (m11);
   schedule (m11) C (m11);
endmodule

import "BVI" NCChildB =
module mkNCChildB (NCMeths);
   method m0() enable(EN_m0);
   method m1() enable(EN_m1);
   method m2() enable(EN_m2);
   method m3() enable(EN_m3);
   method m4() enable(EN_m4);
   method m5() enable(EN_m5);
   method m6() enable(EN_m6);
   method m7() enable(EN_m7);
   method m8() enable(EN_m8);
   method m9() enable(EN_m9);
   method m10() enable(EN_m10);
   method m11() enable(EN_m11);
   schedule (m0) CF (m11);
   schedule (m0) C (m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10);
   schedule (m1) CF (m3, m7, m11);
   schedule (m1) SB (m10);
   schedule (m1) C (m1, m4, m8);
   schedule (m2) CF (m2, m4, m8, m11);
   schedule (m2) SB (m1, m3);
   schedule (m2) SBR (m6, m10);
   schedule (m2) C (m5, m9);
   schedule (m3) CF (m5, m9, m11);
   schedule (m3) SBR (m3);
   schedule (m3) C (m6, m10);
   schedule (m4) CF (m6, m10, m11);
   schedule (m4) SB (m3);
   schedule (m4) SBR (m8);
   schedule (m4) C (m4, m7);
   schedule (m5) CF (m5, m7, m11);
   schedule (m5) SB (m4, m6, m10);
   schedule (m5) SBR (m1, m9);
   schedule (m5) C (m8);
   schedule (m6) CF (m8, m11);
   schedule (m6) SB (m1);
   schedule (m6) SBR (m6, m10);
   schedule (m6) C (m9);
   schedule (m7) CF (m9, m11);
   schedule (m7) SB (m2, m6, m8);
   schedule (m7) SBR (m3);
   schedule (m7) C (m7, m10);
   schedule (m8) CF (m8, m10, m11);
   schedule (m8) SB (m3);
   schedule (m9) CF (m11);
   schedule (m9) SB (m4, m8, m10);
   schedule (m9) SBR (m1, m9);
   schedule (m10) CF (m11);
   schedule (m10) C (m10);
   schedule (m11) CF (m11);
endmodule

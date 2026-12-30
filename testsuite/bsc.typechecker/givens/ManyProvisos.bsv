package ManyProvisos;

// One definition with 32 provisos of 32 classes; each is used once.

typeclass P1#(type t); function t p1(t x); endtypeclass
typeclass P2#(type t); function t p2(t x); endtypeclass
typeclass P3#(type t); function t p3(t x); endtypeclass
typeclass P4#(type t); function t p4(t x); endtypeclass
typeclass P5#(type t); function t p5(t x); endtypeclass
typeclass P6#(type t); function t p6(t x); endtypeclass
typeclass P7#(type t); function t p7(t x); endtypeclass
typeclass P8#(type t); function t p8(t x); endtypeclass
typeclass P9#(type t); function t p9(t x); endtypeclass
typeclass P10#(type t); function t p10(t x); endtypeclass
typeclass P11#(type t); function t p11(t x); endtypeclass
typeclass P12#(type t); function t p12(t x); endtypeclass
typeclass P13#(type t); function t p13(t x); endtypeclass
typeclass P14#(type t); function t p14(t x); endtypeclass
typeclass P15#(type t); function t p15(t x); endtypeclass
typeclass P16#(type t); function t p16(t x); endtypeclass
typeclass P17#(type t); function t p17(t x); endtypeclass
typeclass P18#(type t); function t p18(t x); endtypeclass
typeclass P19#(type t); function t p19(t x); endtypeclass
typeclass P20#(type t); function t p20(t x); endtypeclass
typeclass P21#(type t); function t p21(t x); endtypeclass
typeclass P22#(type t); function t p22(t x); endtypeclass
typeclass P23#(type t); function t p23(t x); endtypeclass
typeclass P24#(type t); function t p24(t x); endtypeclass
typeclass P25#(type t); function t p25(t x); endtypeclass
typeclass P26#(type t); function t p26(t x); endtypeclass
typeclass P27#(type t); function t p27(t x); endtypeclass
typeclass P28#(type t); function t p28(t x); endtypeclass
typeclass P29#(type t); function t p29(t x); endtypeclass
typeclass P30#(type t); function t p30(t x); endtypeclass
typeclass P31#(type t); function t p31(t x); endtypeclass
typeclass P32#(type t); function t p32(t x); endtypeclass

function t useAll(t x)
   provisos (P1#(t), P2#(t), P3#(t), P4#(t), P5#(t), P6#(t), P7#(t), P8#(t),
             P9#(t), P10#(t), P11#(t), P12#(t), P13#(t), P14#(t), P15#(t), P16#(t),
             P17#(t), P18#(t), P19#(t), P20#(t), P21#(t), P22#(t), P23#(t), P24#(t),
             P25#(t), P26#(t), P27#(t), P28#(t), P29#(t), P30#(t), P31#(t), P32#(t));
   t y = x;
   y = p1(y); y = p2(y); y = p3(y); y = p4(y); y = p5(y); y = p6(y); y = p7(y); y = p8(y);
   y = p9(y); y = p10(y); y = p11(y); y = p12(y); y = p13(y); y = p14(y); y = p15(y); y = p16(y);
   y = p17(y); y = p18(y); y = p19(y); y = p20(y); y = p21(y); y = p22(y); y = p23(y); y = p24(y);
   y = p25(y); y = p26(y); y = p27(y); y = p28(y); y = p29(y); y = p30(y); y = p31(y); y = p32(y);
   return y;
endfunction

endpackage

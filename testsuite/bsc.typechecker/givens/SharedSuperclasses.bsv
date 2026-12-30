package SharedSuperclasses;

// A hierarchy in which every class is reached through two paths at each of
// 24 levels: D<i> has the superclasses L<i> and R<i>, and both have the
// superclass D<i-1>.  The given of useBottom reaches D0 through 2^24 paths.

typeclass D0#(type t);
   function t bottom(t x);
endtypeclass

typeclass L1#(type t) provisos (D0#(t)); endtypeclass typeclass R1#(type t) provisos (D0#(t)); endtypeclass
typeclass D1#(type t) provisos (L1#(t), R1#(t)); endtypeclass
typeclass L2#(type t) provisos (D1#(t)); endtypeclass typeclass R2#(type t) provisos (D1#(t)); endtypeclass
typeclass D2#(type t) provisos (L2#(t), R2#(t)); endtypeclass
typeclass L3#(type t) provisos (D2#(t)); endtypeclass typeclass R3#(type t) provisos (D2#(t)); endtypeclass
typeclass D3#(type t) provisos (L3#(t), R3#(t)); endtypeclass
typeclass L4#(type t) provisos (D3#(t)); endtypeclass typeclass R4#(type t) provisos (D3#(t)); endtypeclass
typeclass D4#(type t) provisos (L4#(t), R4#(t)); endtypeclass
typeclass L5#(type t) provisos (D4#(t)); endtypeclass typeclass R5#(type t) provisos (D4#(t)); endtypeclass
typeclass D5#(type t) provisos (L5#(t), R5#(t)); endtypeclass
typeclass L6#(type t) provisos (D5#(t)); endtypeclass typeclass R6#(type t) provisos (D5#(t)); endtypeclass
typeclass D6#(type t) provisos (L6#(t), R6#(t)); endtypeclass
typeclass L7#(type t) provisos (D6#(t)); endtypeclass typeclass R7#(type t) provisos (D6#(t)); endtypeclass
typeclass D7#(type t) provisos (L7#(t), R7#(t)); endtypeclass
typeclass L8#(type t) provisos (D7#(t)); endtypeclass typeclass R8#(type t) provisos (D7#(t)); endtypeclass
typeclass D8#(type t) provisos (L8#(t), R8#(t)); endtypeclass
typeclass L9#(type t) provisos (D8#(t)); endtypeclass typeclass R9#(type t) provisos (D8#(t)); endtypeclass
typeclass D9#(type t) provisos (L9#(t), R9#(t)); endtypeclass
typeclass L10#(type t) provisos (D9#(t)); endtypeclass typeclass R10#(type t) provisos (D9#(t)); endtypeclass
typeclass D10#(type t) provisos (L10#(t), R10#(t)); endtypeclass
typeclass L11#(type t) provisos (D10#(t)); endtypeclass typeclass R11#(type t) provisos (D10#(t)); endtypeclass
typeclass D11#(type t) provisos (L11#(t), R11#(t)); endtypeclass
typeclass L12#(type t) provisos (D11#(t)); endtypeclass typeclass R12#(type t) provisos (D11#(t)); endtypeclass
typeclass D12#(type t) provisos (L12#(t), R12#(t)); endtypeclass
typeclass L13#(type t) provisos (D12#(t)); endtypeclass typeclass R13#(type t) provisos (D12#(t)); endtypeclass
typeclass D13#(type t) provisos (L13#(t), R13#(t)); endtypeclass
typeclass L14#(type t) provisos (D13#(t)); endtypeclass typeclass R14#(type t) provisos (D13#(t)); endtypeclass
typeclass D14#(type t) provisos (L14#(t), R14#(t)); endtypeclass
typeclass L15#(type t) provisos (D14#(t)); endtypeclass typeclass R15#(type t) provisos (D14#(t)); endtypeclass
typeclass D15#(type t) provisos (L15#(t), R15#(t)); endtypeclass
typeclass L16#(type t) provisos (D15#(t)); endtypeclass typeclass R16#(type t) provisos (D15#(t)); endtypeclass
typeclass D16#(type t) provisos (L16#(t), R16#(t)); endtypeclass
typeclass L17#(type t) provisos (D16#(t)); endtypeclass typeclass R17#(type t) provisos (D16#(t)); endtypeclass
typeclass D17#(type t) provisos (L17#(t), R17#(t)); endtypeclass
typeclass L18#(type t) provisos (D17#(t)); endtypeclass typeclass R18#(type t) provisos (D17#(t)); endtypeclass
typeclass D18#(type t) provisos (L18#(t), R18#(t)); endtypeclass
typeclass L19#(type t) provisos (D18#(t)); endtypeclass typeclass R19#(type t) provisos (D18#(t)); endtypeclass
typeclass D19#(type t) provisos (L19#(t), R19#(t)); endtypeclass
typeclass L20#(type t) provisos (D19#(t)); endtypeclass typeclass R20#(type t) provisos (D19#(t)); endtypeclass
typeclass D20#(type t) provisos (L20#(t), R20#(t)); endtypeclass
typeclass L21#(type t) provisos (D20#(t)); endtypeclass typeclass R21#(type t) provisos (D20#(t)); endtypeclass
typeclass D21#(type t) provisos (L21#(t), R21#(t)); endtypeclass
typeclass L22#(type t) provisos (D21#(t)); endtypeclass typeclass R22#(type t) provisos (D21#(t)); endtypeclass
typeclass D22#(type t) provisos (L22#(t), R22#(t)); endtypeclass
typeclass L23#(type t) provisos (D22#(t)); endtypeclass typeclass R23#(type t) provisos (D22#(t)); endtypeclass
typeclass D23#(type t) provisos (L23#(t), R23#(t)); endtypeclass
typeclass L24#(type t) provisos (D23#(t)); endtypeclass typeclass R24#(type t) provisos (D23#(t)); endtypeclass
typeclass D24#(type t) provisos (L24#(t), R24#(t)); endtypeclass

typeclass Top#(type t) provisos (D24#(t));
   function t top(t x);
endtypeclass

function t useTop(t x) provisos (Top#(t)) = top(x);

function t useBottom(t x) provisos (Top#(t)) = bottom(x);

endpackage

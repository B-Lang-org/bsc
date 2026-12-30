package FlowA;

import Vector::*;

typedef struct { Bool flag; Maybe#(Bool) opt; } RecA deriving (Bits, Eq);

function Maybe#(Bool) firstUse(Bool b) = tagged Valid b;

function Maybe#(Bool) secondUse(Bool b) = tagged Invalid;

interface IfcA;
   method Maybe#(Bool) get();
   method Action put(Vector#(4, Bool) v);
endinterface

endpackage

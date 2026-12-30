package PatternRealImport;

import PatternRealProvider :: *;

typedef struct {
   Bool b;
} T;

// inherits the default that is read from the .bo
instance Arm#(T);
endinstance

(* synthesize *)
module sysPatternRealImport(Empty);
   T t = T { b: True };
   messageM("arm(-1.5, 0.25, 1.5) = " + integerToString(arm(t, -1.5))
            + integerToString(arm(t, 0.25)) + integerToString(arm(t, 1.5)));
endmodule

endpackage

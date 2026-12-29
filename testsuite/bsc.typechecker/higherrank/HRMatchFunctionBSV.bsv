typedef struct {
   function Bit#(sa) wrap(a x) provisos (Bits#(a, sa));
} Tech;

typedef struct {
   Tuple2#(a, Bool) two provisos (Eq#(a));
} Q#(type a);

// a match statement in a function keeps the type of a polymorphic member
function Bit#(9) useWrap(Tech t0);
   match Tech { wrap: .w } = t0;
   return { w(True), w(8'hAB) };
endfunction

// a tuple pattern on a member with provisos instantiates the member once
function Bit#(8) pickQ(Q#(Bit#(8)) q);
   match Q { two: {.a, .b} } = q;
   return b ? a : 0;
endfunction

(* synthesize *)
module sysHRMatchFunctionBSV();
   rule run;
      Q#(Bit#(8)) q = Q { two: tuple2(5, True) };
      $display("w=%0h q=%0d", useWrap(Tech { wrap: pack }), pickQ(q));
      $finish(0);
   endrule
endmodule

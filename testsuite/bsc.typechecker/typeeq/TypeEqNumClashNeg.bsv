package TypeEqNumClashNeg;

// No equality scope is involved: two different numeric literals are reported
// as an unsatisfied numeric proviso (T0131), as before, not as T0080.
function Tuple2#(Bit#(TAdd#(n, 1)), Bit#(n)) mk(Bit#(n) x);
   return tuple2({1'b0, x}, x);
endfunction

function Bit#(4) test();
   Tuple2#(Bit#(4), Bit#(2)) p = mk(?);
   return tpl_1(p);
endfunction

endpackage

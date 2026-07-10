package IncoherentNumBatch;

// A class declared incoherent.  The use below matches the first
// instance directly (no instance is skipped), so the match is final
// and its proviso Add#(n, n, m) goes to the solver batch of
// "doublePick", with the given Mul#(n, 2, m).  Only the solver can
// prove it: the use is polymorphic, so Add#(n, n, m) is not ground,
// and no instance or given of Add supplies it.  The case where an
// instance is skipped is in IncoherentSkippedInstance.bsv.

typeclass incoherent Pick#(type a, type b) dependencies (a determines b);
  function b pick(a x);
endtypeclass

instance Pick#(Bit#(n), Bit#(m)) provisos (Add#(n, n, m));
  function pick(x) = {x, x};
endinstance

instance Pick#(a, a);
  function pick(x) = x;
endinstance

function Bit#(m) doublePick(Bit#(n) x) provisos (Mul#(n, 2, m));
  return pick(x);
endfunction

(* synthesize *)
module mkIncoherentNumBatch();
  rule r;
    Bit#(4) v = 9;
    Bit#(8) doubled = doublePick(v);
    $display(doubled);
  endrule
endmodule
endpackage

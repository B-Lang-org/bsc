package DebtRidesUp;

// A local function without numeric provisos cannot prove its numeric
// proviso itself: the predicate is passed up, without a solver query,
// to the enclosing definition, whose proviso proves it.  Only the
// solver can prove it: from Mul#(a, 2, b) prove Add#(a, a, b), which
// no instance of Add can produce (its third argument is fixed to b)
// and no given of Add supplies.

function Bit#(b) outer(Bit#(a) x) provisos (Mul#(a, 2, b));
  function Bit#(b) inner(Bit#(a) p);
    return {p, p};
  endfunction
  return inner(x);
endfunction

(* synthesize *)
module mkDebtRidesUp();
  rule r;
    Bit#(3) x = 5;
    $display(outer(x));
  endrule
endmodule
endpackage

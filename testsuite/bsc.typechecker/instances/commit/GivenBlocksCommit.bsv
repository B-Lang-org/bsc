package GivenBlocksCommit;

// A given and a catch-all instance of the same class.  The proviso
// of "outer" is itself reduced through the catch-all instance, so it
// discharges the subgoals of the inner Sober#(t) whether or not that
// constraint is committed.  GivenBlocksNestedCommit.bs is the case
// in which a given must block a commit.

typeclass Sober#(type t);
  function Bit#(8) sober(t x);
endtypeclass

instance Sober#(a) provisos (Bits#(a, sa), Add#(sa, 1, sb));
  function sober(x) = 7;
endinstance

function Bit#(8) outer(t x) provisos (Sober#(t));
  function Bit#(8) innerF(t y);
    return sober(y);
  endfunction
  return innerF(x);
endfunction

(* synthesize *)
module mkGivenBlocksCommit();
  rule r;
    $display(outer(True));
  endrule
endmodule
endpackage

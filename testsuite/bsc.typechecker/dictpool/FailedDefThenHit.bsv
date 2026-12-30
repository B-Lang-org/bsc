package FailedDefThenHit;

// The second function records a Bits dictionary and then fails to
// typecheck.  The third function reuses that dictionary.  With
// -continue-after-errors the package must compile apart from the one
// reported error.

function Bit#(5) pack2(Maybe#(Maybe#(Bit#(3))) x) = pack(x);

function Bit#(6) pack3Bad(Maybe#(Maybe#(Maybe#(Bit#(3)))) x);
   Bool bad = 5;
   return pack(x);
endfunction

function Bit#(6) pack3(Maybe#(Maybe#(Maybe#(Bit#(3)))) x) = pack(x);

endpackage

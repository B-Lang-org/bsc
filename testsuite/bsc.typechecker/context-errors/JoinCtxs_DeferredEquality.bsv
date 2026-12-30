package JoinCtxs_DeferredEquality;

function Bit#(c) ext(Bit#(a) x, Bit#(b) w) provisos (Add#(a, b, c));
   return {x, w};
endfunction

// The two Add predicates have the same first two arguments, so they share
// a group.  Their third arguments unify only up to a numeric equality that
// is solved later, so the two predicates are not joined.
function Bool f(Bit#(a) x, Bit#(b) w, Bit#(TAdd#(n, 1)) u, Bit#(TMul#(k, 2)) v);
   Bit#(TAdd#(n, 1)) r1 = ext(x, w);
   Bit#(TMul#(k, 2)) r2 = ext(x, w);
   return (r1 == u) && (r2 == v);
endfunction

endpackage

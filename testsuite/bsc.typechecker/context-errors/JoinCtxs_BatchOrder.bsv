package JoinCtxs_BatchOrder;

// No provisos on purpose: the T0030 message lists, for each needed context,
// the locations of the duplicate predicates in the order they were joined.
function Bool f(a x, a y, a z);
   a s = x + y + z + x;
   return (s == x) && (y == z) && (z == x);
endfunction

endpackage

package LocalLetEnclosingGivens;

// The numeric proviso of the implicitly typed local binding "y" needs
// the provisos of both enclosing functions: 2n = m and m + k = j give
// n + n + k = j.  Only the SAT solver can prove it.

function Bool outer(Bit#(n) x, Bit#(m) z) provisos (Mul#(n, 2, m));
   function Bool inner(Bit#(k) w, Bit#(j) v) provisos (Add#(m, k, j));
      let y = ({x, x, w} == v);
      return y;
   endfunction
   return inner(1'b0, {z, 1'b1});
endfunction

endpackage

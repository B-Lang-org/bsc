package GuardOrderA;

typedef enum { P, Q, R } PQR deriving (Bits, Eq);

// The warning lists the same examples whether this package is compiled
// alone or after GuardOrderB, which mentions the guard variables first and
// in another order.
function Bit#(1) guarded(PQR x, Bool gq1, Bool hq2, Bool kq3);
   return (case (x) matches
              P &&& (gq1 && (hq2 || kq3)): 1;
              Q &&& (gq1 && (hq2 || kq3)): 0;
           endcase);
endfunction

endpackage

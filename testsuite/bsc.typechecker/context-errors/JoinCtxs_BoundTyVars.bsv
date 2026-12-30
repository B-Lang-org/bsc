package JoinCtxs_BoundTyVars;

// two size variables of one type, both bound by the signature: predicates
// with sa and sb share a group and cannot be joined with each other,
// while the equal ones can
function Bool h(a x) provisos (Bits#(a, sa), Bits#(a, sb));
   Bit#(sa) p1 = pack(x);
   Bit#(sb) p2 = pack(x);
   Bit#(sa) p3 = pack(x);
   Bit#(sb) p4 = pack(x);
   Bit#(sa) p5 = pack(x);
   Bit#(sb) p6 = pack(x);
   return (p1 == p3) && (p2 == p4) && (p5 == p1) && (p6 == p2);
endfunction

function Bool h2(a x, Bit#(sa) u, Bit#(sb) v);
   Bit#(sa) p1 = pack(x);
   Bit#(sb) p2 = pack(x);
   Bit#(sa) p3 = pack(x);
   Bit#(sb) p4 = pack(x);
   return (p1 == p3) && (p2 == p4) && (p1 == u) && (p2 == v);
endfunction

endpackage

package JoinCtxs_LaterGroups;

typeclass D#(type t);
   function Bool dd(t x);
endtypeclass

instance D#(Bool);
   function dd(x) = x;
endinstance

typeclass C2#(type a, type b) dependencies (a determines b);
   function b conv(a x);
endtypeclass

instance C2#(Bool, Bool);
   function conv(x) = x;
endinstance

typeclass E#(type t);
   function Bool ee(t x);
endtypeclass

instance E#(Bool);
   function ee(x) = x;
endinstance

// a join with a non-empty unifier in the C2 group turns predicates of the
// D and E groups into equal ones
function Bool q(a x) provisos (C2#(a, b), D#(b), E#(b));
   let y1 = conv(x);
   let y2 = conv(x);
   let y3 = conv(x);
   let y4 = conv(x);
   return dd(y1) && ee(y2) && dd(y3) && ee(y4) && dd(y2) && ee(y1) && dd(y4) && ee(y3);
endfunction

function Bool q2(a x);
   let y1 = conv(x);
   let y2 = conv(x);
   let y3 = conv(x);
   return dd(y1) && ee(y2) && dd(y3) && ee(y1) && dd(y2) && ee(y3);
endfunction

endpackage

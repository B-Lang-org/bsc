package HoleBsvForms;

// "__" is a typed hole in every expression position: also where the
// dont-care "?" needs parentheses, and in a default of a typeclass.

function Maybe#(Bit#(8)) f1();
   Maybe#(Bit#(8)) m = tagged Valid __;
   return m;
endfunction

typeclass C#(type a);
   function Bit#(8) cval(a x);
      return __;
   endfunction
   function Bit#(4) cname(a x);
endtypeclass

instance C#(Bool);
   function Bit#(4) cname(Bool x) = 1;
endinstance

instance C#(Bit#(4));
   function Bit#(4) cname(Bit#(4) x) = 2;
endinstance

endpackage

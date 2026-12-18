package LocalKind;

function Bool g1();
   Prelude::Maybe#(Prelude::Bool) a = tagged Invalid;
   return isValid(a);
endfunction

function Bool g2();
   Prelude::Maybe#(Prelude::Bool, Prelude::Bool) b = tagged Invalid;
   return True;
endfunction

endpackage

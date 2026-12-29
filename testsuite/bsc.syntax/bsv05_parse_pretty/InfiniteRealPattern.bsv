// An infinite real literal in a pattern is printed as a literal that
// overflows, with either sign.
function Integer arm(Real x);
   return (case (x) matches
              1e309: 0;
              -1e309: 1;
              default: 2;
           endcase);
endfunction

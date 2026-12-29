// Real literal patterns are printed as patterns that are read back.
function Integer arm(Real x);
   return (case (x) matches
              -1.5: 0;
              0.01: 1;
              12345678.9: 2;
              1e22: 3;
              default: 4;
           endcase);
endfunction

// A real literal that overflows is infinite.  No other literal has that
// value, so a warning shows it as a literal that overflows.  The literal
// that is shown is read as the same value.
function Bool infiniteReal(Real x);
   return (case (x) matches
              1e309: False;
              2e309: True;
              1.0e309: True;
              -1e309: False;
              -1.0e309: True;
           endcase);
endfunction

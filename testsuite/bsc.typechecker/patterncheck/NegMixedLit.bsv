// a literal pattern with wildcard digits cannot be negated
function Bool f(Bit#(4) x);
   return (case (x) matches
              -4'b10?1: True;
              default: False;
           endcase);
endfunction

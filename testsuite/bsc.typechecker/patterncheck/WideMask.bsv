// A pattern with wildcard digits is analyzed on a Bit type of at most 64
// bits.  The same incomplete match is reported at 64 bits and gets no
// warning at 65.

function Bool narrow(Bit#(64) x);
   return (case (x) matches
              64'h0???????????????: True;
           endcase);
endfunction

function Bool wide(Bit#(65) x);
   return (case (x) matches
              65'h0????????????????: True;
           endcase);
endfunction

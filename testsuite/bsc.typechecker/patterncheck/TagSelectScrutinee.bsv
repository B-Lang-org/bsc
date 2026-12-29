typedef union tagged {
   void None;
   Bool Some;
} Opt deriving (Bits, Eq);

// The matched expression uses the ".Tag" selection sugar.  The case is the
// user's own, so it is checked like a case on a plain variable.
function Bit#(1) incomplete(Opt o);
   return (case (o.Some) matches
              True: 1;
           endcase);
endfunction

function Bit#(1) redundant(Opt o);
   return (case (o.Some) matches
              True: 1;
              True: 0;
              default: 0;
           endcase);
endfunction

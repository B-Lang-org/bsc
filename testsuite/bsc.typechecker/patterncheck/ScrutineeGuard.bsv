// The guard of the first arm is the matched variable itself, so the arm
// matches whenever its pattern does and the two arms are complete.
function Bit#(1) scrutGuard(Bool b);
   return (case (b) matches
              True &&& b: 1;
              False: 0;
           endcase);
endfunction

// A guard on another variable can fail, which leaves True unmatched.
function Bit#(1) otherGuard(Bool b, Bool c);
   return (case (b) matches
              True &&& c: 1;
              False: 0;
           endcase);
endfunction

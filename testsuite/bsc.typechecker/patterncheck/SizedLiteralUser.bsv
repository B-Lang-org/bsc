// SizedLiteral is an open class.  At a type other than Bit, UInt and Int
// the value of a sized literal comes from the instance in scope, so the
// literal is not compared with other literals: here 1'b0 is 1, and the
// second arm is the one that matches 0.
instance SizedLiteral#(Integer, 1);
   function Integer fromSizedInteger(Bit#(1) b) = 1;
endinstance

function Integer f(Integer x);
   return (case (x) matches
              1'b0: 10;
              0: 20;
              default: 30;
           endcase);
endfunction

// The same holds with a minus sign: -1'b0 and -1'b1 are both 1 here, so
// neither the arm for 0 nor the arm for -1 is one that can never match.
function Integer g(Integer x);
   return (case (x) matches
              -1'b0: 10;
              0: 20;
              -1'b1: 30;
              -1: 40;
              default: 50;
           endcase);
endfunction

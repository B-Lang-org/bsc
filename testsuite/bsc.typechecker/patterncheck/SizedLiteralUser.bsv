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

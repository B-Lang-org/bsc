// RealLiteral is an open class.  At a type other than Real the value of a
// real literal comes from the instance in scope, so the literal is not
// compared with other literals, also at a type whose integer literals are
// compared.  Here every real literal is 0.
instance RealLiteral#(Integer);
   function Integer fromReal(Real x) = 0;
endinstance

instance RealLiteral#(Bit#(1));
   function Bit#(1) fromReal(Real x) = 0;
endinstance

// Not reported as incomplete, and the second arm is not reported.
function Bool unboundedTarget(Integer x);
   return (case (x) matches
              1.0: False;
              2.0: True;
           endcase);
endfunction

// Two literals do not use up a type with two values: the default arm is
// the one that matches 1.
function Bool finiteTarget(Bit#(1) x);
   return (case (x) matches
              1.0: False;
              2.0: True;
              default: False;
           endcase);
endfunction

typedef union tagged {
   Bit#(1) Payload;
   void Other;
} Outer deriving (Bits, Eq);

// The tags around such a literal are still analyzed: a missing tag and a
// repeated tag are reported.
function Bool missingTag(Outer x);
   return (case (x) matches
              tagged Payload 1.0: True;
           endcase);
endfunction

function Bool repeatedTag(Outer x);
   return (case (x) matches
              tagged Payload 1.0: True;
              tagged Other: False;
              tagged Other: True;
           endcase);
endfunction

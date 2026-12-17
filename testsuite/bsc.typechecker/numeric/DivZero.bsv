// There is no instance of Div with a divisor of zero

function Bit#(n) quot(Bit#(a) x, Bit#(b) y) provisos (Div#(a, b, n));
   return 0;
endfunction

// the quotient is not known
function Bool fn1(Bit#(8) x, Bit#(0) y);
   return (quot(x, y) == 0);
endfunction

// the quotient is known
function Bit#(4) fn2(Bit#(8) x, Bit#(0) y);
   return quot(x, y);
endfunction

// the dividend is also zero
function Bit#(0) fn3(Bit#(0) x, Bit#(0) y);
   return quot(x, y);
endfunction

// the dividend is a type variable
function Bit#(TDiv#(a, 0)) fn4(Bit#(a) x, Bit#(0) y);
   return quot(x, y);
endfunction

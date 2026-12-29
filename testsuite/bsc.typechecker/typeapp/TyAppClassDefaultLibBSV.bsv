package TyAppClassDefaultLibBSV;

// A default of a typeclass member with a type argument and a local function.
typeclass Code#(type a);
    function Bit#(8) code(a x);
    function Bit#(8) twiceCode(a x);
        Bit#(8) c = code#(type a)(x);
        function Bit#(8) twice(Bit#(8) y) = y + y;
        return twice(c);
    endfunction
endtypeclass

instance Code#(Bool);
    function Bit#(8) code(Bool x) = (x ? 3 : 4);
endinstance

endpackage

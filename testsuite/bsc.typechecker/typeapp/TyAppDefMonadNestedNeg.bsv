function t ident(t x) = x;

typeclass Cls#(type a);
    function Maybe#(a) dflt();
    function Maybe#(a) dflt() = ident#(type Maybe#(module))(tagged Invalid);
endtypeclass

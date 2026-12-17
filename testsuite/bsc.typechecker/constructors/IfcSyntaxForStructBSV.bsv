package IfcSyntaxForStructBSV;

// Interface syntax which constructs a struct is reported

typedef struct {
   Int#(8) bar;
} Foo;

typedef Foo FooAlias;

typedef struct {
   t first;
   t second;
} Pair#(type t);

typedef Pair#(Bool) BoolPair;

// an interface expression
function Foo foo1();
   return (interface Foo;
              method bar = 0;
           endinterface);
endfunction

// a module which defines the fields as methods
module mkFoo2(Foo);
   method bar = 0;
endmodule

// through a type alias
function FooAlias foo3();
   return (interface FooAlias;
              method bar = 0;
           endinterface);
endfunction

// through a type alias which applies type arguments
module mkPair4(BoolPair);
   method first = True;
   method second = False;
endmodule

endpackage

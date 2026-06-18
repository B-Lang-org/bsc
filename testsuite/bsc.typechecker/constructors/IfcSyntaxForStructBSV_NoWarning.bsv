package IfcSyntaxForStructBSV_NoWarning;

// None of these is reported as interface syntax which constructs a struct

typedef struct {
} Null;

interface Ifc;
   method Bool get();
endinterface

typedef Ifc IfcAlias;

// A module which defines no methods.  BSC adds its result, which is a
// struct here ("void" is the struct PrimUnit).
module mkNull1(Null);
endmodule

module mkNull2(Null);
   Reg#(Bool) r <- mkReg(False);
   rule flip;
      r <= !r;
   endrule
endmodule

module mkVoid3(void);
   Reg#(Bool) r <- mkReg(False);
endmodule

// The result is added in each branch when the module ends in an
// if-statement
module mkNull4#(Bool b)(Null);
   Reg#(Bool) r <- mkReg(False);
   if (b) begin
      rule flip;
         r <= !r;
      endrule
   end
endmodule

// interface syntax which constructs an interface, also through an alias
module mkIfc5(Ifc);
   method get = True;
endmodule

function IfcAlias ifc6();
   return (interface IfcAlias;
              method get = True;
           endinterface);
endfunction

// the other direction: struct syntax which constructs an interface
function Ifc ifc7();
   return Ifc { get: True };
endfunction

endpackage

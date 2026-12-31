// A numeric type without a variable that is not a number has no value

interface IfcN#(numeric type n);
   method Bit#(n) m(Bit#(n) x);
endinterface

`ifdef LOG0
typedef TLog#(0) NoValue;
`else
typedef TSub#(3, 4) NoValue;
`endif

(* synthesize *)
`ifdef REG
module mkNoValueType(Empty);
   Reg#(Bit#(NoValue)) r <- mkReg(0);
endmodule
`else
module mkNoValueType(IfcN#(NoValue));
   method m(x) = ~x;
endmodule
`endif

// Two interface types whose names and arguments give the same text when
// they are joined with underscores

interface Ifc_n#(numeric type m);
   method Bit#(m) f(Bit#(m) x);
endinterface

interface Ifc#(numeric type n, numeric type m);
   method Bit#(n) g(Bit#(m) x);
endinterface

(* synthesize *)
module mkNameA(Ifc_n#(m));
   method f(x) = ~x;
endmodule

(* synthesize *)
module mkNameB(Ifc#(n, m));
   method g(x) = 0;
endmodule

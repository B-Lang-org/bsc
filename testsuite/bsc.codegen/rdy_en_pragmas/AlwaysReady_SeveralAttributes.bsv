// Several always_ready and always_enabled attributes on one module.
// Every attribute is consulted, a subinterface method is matched by its
// flattened name, and always_enabled implies always_ready.

interface Sub;
   method Action put(Bit#(8) x);
   method Bit#(8) get();
endinterface

interface Ifc;
   method Action a(Bit#(8) x);
   method Action b(Bit#(8) x);
   method Bit#(8) c();
   interface Sub s;
endinterface

module mkBody (Ifc);
   Reg#(Bit#(8)) ra <- mkRegU;
   Reg#(Bit#(8)) rb <- mkRegU;
   Reg#(Bit#(8)) rs <- mkRegU;

   method Action a(x);
      ra <= x;
   endmethod
   method Action b(x);
      rb <= x;
   endmethod
   method c = ra + rb;
   interface Sub s;
      method Action put(x);
         rs <= x;
      endmethod
      method get = rs;
   endinterface
endmodule

// Two lists
(* synthesize, always_enabled = "a", always_ready = "b, s.get" *)
module mkSeveralLists (Ifc);
   Ifc i <- mkBody;
   return i;
endmodule

// A list, then an attribute for the whole module
(* synthesize, always_enabled = "a", always_ready *)
module mkSeveralListWhole (Ifc);
   Ifc i <- mkBody;
   return i;
endmodule

// An attribute for the whole module, then a list
(* synthesize, always_ready, always_enabled = "a" *)
module mkSeveralWholeList (Ifc);
   Ifc i <- mkBody;
   return i;
endmodule

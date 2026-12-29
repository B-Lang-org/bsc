// Only Bit and Bool ports: neither module has a pack or unpack observation.
// The top-level input collides with the dollar-removed submodule argument.
package DeclaredNames;

interface ByteSink;
   method Action put(Bit#(8) payload);
   method Bit#(8) get;
endinterface

(* synthesize *)
module mkDeclaredSink(ByteSink);
   Reg#(Bit#(8)) value <- mkReg(0);
   method Action put(Bit#(8) payload);
      value <= payload;
   endmethod
   method Bit#(8) get = value;
endmodule

interface Declared;
   (* prefix = "" *)
   method Action send((* port = "sink_put_payload" *) Bit#(8) payload);
   method Bit#(8) result;
endinterface

(* synthesize *)
module mkDeclaredNames(Declared);
   ByteSink sink <- mkDeclaredSink;
   method Action send(Bit#(8) payload);
      sink.put(payload);
   endmethod
   method Bit#(8) result = sink.get;
endmodule

endpackage

package ResultPortNames;

typedef struct { Bit#(4) high; Bit#(4) low; } Nibbles deriving (Bits);
typedef struct { Bit#(3) tag; Bit#(5) payload; } TaggedPayload deriving (Bits);

// The result port of "first" has the name of the method "second".
interface Renamed;
   (* result = "second" *) method Bit#(8) first;
   (* result = "third" *)  method Bit#(8) second;
   method Action load(Nibbles x, TaggedPayload y);
endinterface

(* synthesize *)
module mkResultPortNames(Renamed);
   Reg#(Nibbles) ra <- mkRegU;
   Reg#(TaggedPayload) rb <- mkRegU;
   method first = pack(ra);
   method second = pack(rb);
   method Action load(Nibbles x, TaggedPayload y);
      ra <= x;
      rb <= y;
   endmethod
endmodule

endpackage

typedef struct {
   Bool valid;
   Bit#(8) payload;
} MyPkt deriving (Bits, Eq);

interface Packet;
   method MyPkt packet;
   method Bool same(MyPkt other);
endinterface

function Module#(Reg#(Bit#(8))) mkZeroReg = mkReg(0);

// The public type is polymorphic, but mkZeroReg requires Module.
(* synthesize *)
module mkChild#(MyPkt p)(Packet);
   let r <- mkZeroReg;
   messageM("Building mkChild");
   method packet = MyPkt { valid: p.valid, payload: p.payload + r };
   method Bool same(MyPkt other) = p == other;
endmodule

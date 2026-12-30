import Child::*;

interface Value;
   method Bit#(8) value;
endinterface

(* synthesize *)
module mkMid(Value);
   MyPkt p = MyPkt { valid: True, payload: 42 };
   Packet child <- mkChild(p);
   method value = child.same(p) ? child.packet.payload : 0;
endmodule

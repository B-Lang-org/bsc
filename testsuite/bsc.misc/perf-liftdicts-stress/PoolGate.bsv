package PoolGate;

// Which pool of LiftDicts answers a repeated dictionary.
//
// NodeA and NodeB have the same field types, so their derived Bits
// instances at UInt#(3) need the same dictionaries.  Bits#(UInt#(3), 3)
// is ordinary evidence: its repeats are answered before conversion.
// Add#(3, 3, 6) is found through SizeOf, as an instance that the
// typechecker makes on the spot (a local function applied to a NumEq
// dictionary).  renderEvidence has no form for that, so it is kept out
// of the pre-conversion pool: its repeat is converted again and
// answered by the interned pool.

typedef struct {
   t                 data;
   UInt#(SizeOf#(t)) pad;
} NodeA#(type t) deriving (Bits);

typedef struct {
   t                 data;
   UInt#(SizeOf#(t)) pad;
} NodeB#(type t) deriving (Bits);

function Bit#(6) packA(NodeA#(UInt#(3)) x) = pack(x);
function Bit#(6) packB(NodeB#(UInt#(3)) x) = pack(x);

(* synthesize *)
module sysPoolGate(Empty);
   rule r;
      NodeA#(UInt#(3)) a = NodeA { data: 5, pad: 2 };
      NodeB#(UInt#(3)) b = NodeB { data: 1, pad: 7 };
      $display("a=%b b=%b", packA(a), packB(b));
      $finish(0);
   endrule
endmodule

endpackage

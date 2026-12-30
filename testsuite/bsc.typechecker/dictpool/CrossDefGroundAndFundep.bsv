package CrossDefGroundAndFundep;

import DefaultValue::*;

typedef struct {
  a x;
  b y;
} Pair2#(type a, type b) deriving (Bits, Eq, DefaultValue);

typedef struct {
  Pair2#(a, b) p0;
  Pair2#(a, b) p1;
} Quad4#(type a, type b) deriving (Bits, Eq, DefaultValue);

typedef struct {
  Quad4#(a, b) q0;
  Quad4#(a, b) q1;
} Oct8#(type a, type b) deriving (Bits, Eq, DefaultValue);

typedef Oct8#(UInt#(8), Bit#(16)) BigPayload;

typeclass Codec#(type src, numeric type w, type tag)
  dependencies (src determines (w, tag));
  function Bit#(w) encodeTag(src v, tag t);
endtypeclass

instance Codec#(Oct8#(a, b), sz, Bool)
  provisos (Bits#(Oct8#(a, b), sz));
  function Bit#(sz) encodeTag(Oct8#(a, b) v, Bool t);
    return t ? ~pack(v) : pack(v);
  endfunction
endinstance

// First definition: populates the package pool for ground predicates
// (Eq, DefaultValue) and functional-dependency predicates with open
// output variables (Bits, Codec).
function Bit#(8) useFirst(BigPayload x);
  BigPayload defVal = defaultValue;
  let packedBits = pack(x);
  let codedBits = encodeTag(x, False);
  return (x == defVal) ? packedBits[7:0] : codedBits[7:0];
endfunction

// Second definition: hits the package pool for Eq, DefaultValue, Bits
// (unifying fresh output size variable), and Codec (unifying both fresh
// output variables).
function Bit#(8) useSecond(BigPayload x);
  BigPayload defVal = defaultValue;
  let packedBits = pack(x);
  let codedBits = encodeTag(x, True);
  return (x == defVal) ? codedBits[7:0] : packedBits[7:0];
endfunction

// Third definition: round-trips pack/unpack through the pooled Bits
// instance.
function Bool useThird(BigPayload x);
  BigPayload roundTrip = unpack(pack(x));
  return roundTrip == x;
endfunction

(* synthesize *)
module sysCrossDefGroundAndFundep();
  Reg#(Bool) done <- mkReg(False);
  rule check (!done);
    done <= True;
    BigPayload z = defaultValue;
    $display("first=%0d second=%0d third=%0d",
             useFirst(z), useSecond(z), useThird(z));
    $finish(0);
  endrule
endmodule

endpackage

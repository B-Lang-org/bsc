package PrimitiveTypes;
interface Calc;
 method Bit#(16) result(Bit#(16) a, Bit#(16) b, Bit#(16) c);
endinterface
(* synthesize *) module mkUIntPlain(Calc);
 method Bit#(16) result(Bit#(16) a, Bit#(16) b, Bit#(16) c);
  UInt#(16) x = unpack(a);
  UInt#(16) y = unpack(b);
  UInt#(16) z = unpack(c);
  UInt#(16) sum = x + y;
  return pack((sum * z) ^ (sum >> 3));
 endmethod
endmodule
(* synthesize *) module mkUIntObserved(Calc);
 method Bit#(16) result(Bit#(16) a, Bit#(16) b, Bit#(16) c);
  UInt#(16) x = unpack(a);
  UInt#(16) y = unpack(b);
  UInt#(16) z = unpack(c);
  UInt#(16) sum = unpack(pack(x + y));
  return pack((sum * z) ^ (sum >> 3));
 endmethod
endmodule
(* synthesize *) module mkIntPlain(Calc);
 method Bit#(16) result(Bit#(16) a, Bit#(16) b, Bit#(16) c);
  Int#(16) x = unpack(a);
  Int#(16) y = unpack(b);
  Int#(16) z = unpack(c);
  Int#(16) sum = x + y;
  return pack((sum * z) ^ (sum >> 3));
 endmethod
endmodule
(* synthesize *) module mkIntObserved(Calc);
 method Bit#(16) result(Bit#(16) a, Bit#(16) b, Bit#(16) c);
  Int#(16) x = unpack(a);
  Int#(16) y = unpack(b);
  Int#(16) z = unpack(c);
  Int#(16) sum = unpack(pack(x + y));
  return pack((sum * z) ^ (sum >> 3));
 endmethod
endmodule
interface CompareChoice;
 method Bit#(8) choose(Bit#(8) a, Bit#(8) b, Bit#(8) c, Bit#(8) d, Bit#(8) x, Bit#(8) y, Bool pick);
endinterface
(* synthesize *) module mkPrimitiveBool(CompareChoice);
 method Bit#(8) choose(Bit#(8) a, Bit#(8) b, Bit#(8) c, Bit#(8) d, Bit#(8) x, Bit#(8) y, Bool pick);
  Bool condition = (a == b) && ((c < d) || !pick);
  return condition ? x : y;
 endmethod
endmodule
interface WideProduct; method Bit#(32) result(Bit#(16) a, Bit#(16) b); endinterface
(* synthesize *) module mkRawWideProduct(WideProduct);
 method Bit#(32) result(Bit#(16) a, Bit#(16) b);
  Int#(16) x = unpack(a);
  Int#(16) y = unpack(b);
  return primMul(pack(x),pack(y));
 endmethod
endmodule
(* synthesize *) module mkUnsignedWideProduct(WideProduct);
 method Bit#(32) result(Bit#(16) a, Bit#(16) b);
  UInt#(16) x = unpack(a);
  UInt#(16) y = unpack(b);
  return primMul(pack(x),pack(y));
 endmethod
endmodule
interface RawBit; method Bit#(1) result(Bit#(1) a, Bit#(1) b); endinterface
(* synthesize *) module mkPrimitiveRawBit(RawBit);
 method Bit#(1) result(Bit#(1) a, Bit#(1) b) = a & b;
endmodule
(* synthesize *) module mkPrimitiveRawAdd(Calc);
 method Bit#(16) result(Bit#(16) a, Bit#(16) b, Bit#(16) c) = a + b;
endmodule
interface Shift; method Bit#(16) result(Bit#(16) a, Bit#(4) amount); endinterface
(* synthesize *) module mkPrimitiveShift(Shift);
 method Bit#(16) result(Bit#(16) a, Bit#(4) amount);
  Int#(16) value = unpack(a);
  return pack(value >> amount);
 endmethod
endmodule
(* synthesize *) module mkNumericUnion(Calc);
 method Bit#(16) result(Bit#(16) a, Bit#(16) b, Bit#(16) c);
  Int#(16) signedA = unpack(a);
  Int#(16) signedB = unpack(b);
  UInt#(16) unsignedA = unpack(a);
  UInt#(16) unsignedB = unpack(b);
  Int#(16) signedSum = signedA + signedB;
  UInt#(16) unsignedSum = unsignedA + unsignedB;
  return pack(signedSum >> 3) ^ pack(unsignedSum >> 3);
 endmethod
endmodule
typedef enum { Off, On } Switch deriving (Bits, Eq);
typedef struct { Bit#(4) hi; Bit#(4) lo; } Nibbles deriving (Bits, Eq);
function t fromOneBit(Bit#(1) b) provisos (Bits#(t, 1));
 return unpack(b);
endfunction
interface ObservedBeside;
 method Bit#(2) twice(Bit#(1) b);
 method Bool below(Bit#(8) n);
endinterface
// Each argument has an observed source type, and a primitive operator adds
// Bool or UInt to its candidates.
(* synthesize *) module mkObservedBesidePrimitive(ObservedBeside);
 method Bit#(2) twice(Bit#(1) b);
  Switch s = fromOneBit(b);
  return (s == On) ? 2'b11 : 2'b00;
 endmethod
 method Bool below(Bit#(8) n);
  Nibbles pair = unpack(n);
  return pack(pair) < 8'd100;
 endmethod
endmodule
endpackage

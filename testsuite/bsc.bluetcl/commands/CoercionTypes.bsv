package CoercionTypes;

typedef struct {
    Bit#(4) upper;
    Bit#(4) lower;
} Nibbles deriving (Bits, Eq, FShow);

typedef struct {
    Bit#(3) tag;
    Bit#(5) payload;
} TaggedPayload deriving (Bits, Eq, FShow);

interface CseTypes;
    method Action load(Bit#(8) a, Bit#(8) b);
    method Nibbles nibbles;
    method TaggedPayload taggedPayload;
endinterface

// Two separately written expressions enter different nominal types. Their
// downstream representation is identical, making the shared expression a
// useful test that source-type evidence must be a set.
(* synthesize *)
module mkCseTypes(CseTypes);
    Reg#(Bit#(8)) x <- mkReg(0);
    Reg#(Bit#(8)) y <- mkReg(0);
    Reg#(Nibbles) ns <- mkReg(unpack(0));
    Reg#(TaggedPayload) ts <- mkReg(unpack(0));
    rule update;
        Bit#(8) forNibbles = (x + y) ^ 8'h53;
        Bit#(8) forTagged = (x + y) ^ 8'h53;
        Nibbles nv = unpack(forNibbles);
        TaggedPayload tv = unpack(forTagged);
        ns <= nv;
        ts <= tv;
    endrule
    method Action load(Bit#(8) a, Bit#(8) b);
        x <= a;
        y <= b;
    endmethod
    method Nibbles nibbles = ns;
    method TaggedPayload taggedPayload = ts;
endmodule

interface RepackTypes;
    method Action load(Bit#(8) a);
    method Bit#(16) result;
endinterface

// Both nominal interpretations are otherwise absent from module ports/state.
// The only evidence is in evaluated coercions, including cancellations.
(* synthesize *)
module mkRepackTypes(RepackTypes);
    Reg#(Bit#(8)) x <- mkReg(0);
    Bit#(8) bits = x ^ 8'h53;
    Nibbles nv = unpack(bits);
    TaggedPayload tv = unpack(pack(nv));
    method Action load(Bit#(8) a);
        x <= a;
    endmethod
    method Bit#(16) result = {pack(nv), pack(tv)};
endmodule

interface CancellationType;
    method Action load(Bit#(8) a);
    method Bit#(8) result;
endinterface

// pack(unpack(bits)) can cancel, but that very coercion is still evidence
// that the resulting bit expression was used with the Nibbles layout.
(* synthesize *)
module mkCancellationType(CancellationType);
    Reg#(Bit#(8)) x <- mkReg(0);
    Nibbles interpreted = unpack(x ^ 8'h53);
    method Action load(Bit#(8) a);
        x <= a;
    endmethod
    method Bit#(8) result = pack(interpreted);
endmodule

interface ForcedPack;
    method Action load(Bit#(4) hi, Bit#(4) lo);
    method Bit#(8) result;
endinterface

// Constructing a nominal value then packing it requires evaluating its Bits
// method; there is no opposite unpack coercion to cancel.
(* synthesize *)
module mkForcedPack(ForcedPack);
    Reg#(Bit#(4)) hi <- mkReg(0);
    Reg#(Bit#(4)) lo <- mkReg(0);
    method Action load(Bit#(4) h, Bit#(4) l);
        hi <= h;
        lo <= l;
    endmethod
    method Bit#(8) result = pack(Nibbles {upper: hi, lower: lo});
endmodule

interface ForcedUnpack;
    method Action load(Bit#(8) bits);
    method Bit#(4) upper;
    method Bit#(4) lower;
endinterface

// Field selection forces the unpack method. The source interpretation belongs
// to the eight-bit register leaf, not the four-bit field outputs.
(* synthesize *)
module mkForcedUnpack(ForcedUnpack);
    Reg#(Bit#(8)) x <- mkReg(0);
    Nibbles interpreted = unpack(x);
    method Action load(Bit#(8) bits);
        x <= bits;
    endmethod
    method Bit#(4) upper = interpreted.upper;
    method Bit#(4) lower = interpreted.lower;
endmodule

interface LeafInputType;
    method Bit#(4) upper(Bit#(8) bits);
endinterface

// A combinational method argument is an input-port leaf rather than a local
// definition; it still carries the nominal interpretation consumed by unpack.
(* synthesize *)
module mkLeafInputType(LeafInputType);
    method Bit#(4) upper(Bit#(8) bits);
        Nibbles interpreted = unpack(bits);
        return interpreted.upper;
    endmethod
endmodule

interface ConstantType;
    method Bit#(8) result;
endinterface

// The evaluated result is a literal, but the output port is still a wire
// whose source interpretation must survive releasing the evaluator heap.
(* synthesize *)
module mkConstantType(ConstantType);
    method Bit#(8) result = pack(Nibbles {upper: 5, lower: 3});
endmodule

interface ConstantPair;
    method Bit#(8) typed;
    method Bit#(8) plain;
endinterface

// Two literals with the same bits. Only one of them was written as a
// nominal value: an observation belongs to a wire, not to a value.
(* synthesize *)
module mkConstantPair(ConstantPair);
    method Bit#(8) typed = pack(Nibbles {upper: 5, lower: 3});
    method Bit#(8) plain = 8'h53;
endmodule

interface ZeroReset;
    method Bit#(8) status;
    method Nibbles value;
endinterface

// The reset value of the register is a zero that was read as a struct.
// The plain zero of the other method has no nominal type.
(* synthesize *)
module mkZeroReset(ZeroReset);
    Reg#(Nibbles) ns <- mkReg(unpack(0));
    method Bit#(8) status = 0;
    method Nibbles value = ns;
endmodule

interface ParameterType;
    method Bit#(8) result;
endinterface

// A module parameter is a leaf, like an input port.
(* synthesize *)
module mkParameterType#(parameter Bit#(8) init)(ParameterType);
    Nibbles interpreted = unpack(init);
    method Bit#(8) result = pack(interpreted);
endmodule

interface MemoryRead;
    method Bit#(8) read(Bit#(4) addr);
endinterface

import "BVI" CoercionTypesMemory =
module mkCoercionTypesMemory(MemoryRead);
    default_clock clk(CLK, (*unused*) CLK_GATE);
    default_reset no_reset;
    method DOUT read(ADDR);
    schedule (read) C (read);
endmodule

interface MethodArgumentType;
    method Nibbles get(Bit#(4) addr);
endinterface

// The value of a submodule method that takes an argument is a wire too.
(* synthesize *)
module mkMethodArgumentType(MethodArgumentType);
    MemoryRead mem <- mkCoercionTypesMemory;
    method Nibbles get(Bit#(4) addr) = unpack(mem.read(addr));
endmodule

typedef enum { Off, On } Switch deriving (Bits, Eq, FShow);

function t fromOneBit(Bit#(1) b) provisos (Bits#(t, 1));
    return unpack(b);
endfunction

interface OneBitType;
    method Bit#(2) twice(Bit#(1) b);
endinterface

// The evaluator does not hold a coercion of a one-bit type. In polymorphic
// code such a coercion still reaches it, and gives the same evidence as a
// wider one.
(* synthesize *)
module mkOneBitType(OneBitType);
    method Bit#(2) twice(Bit#(1) b);
        Switch s = fromOneBit(b);
        return (s == On) ? 2'b11 : 2'b00;
    endmethod
endmodule

endpackage

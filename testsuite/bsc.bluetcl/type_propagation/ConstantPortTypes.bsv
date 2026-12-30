package ConstantPortTypes;

typedef struct { Bit#(4) upper; Bit#(4) lower; } Nibbles deriving (Bits, Eq);

interface ConstantPort;
    method Action setA();
    method Action setB(Nibbles v);
    method Action setP();
    method Bit#(8) plainOut;
    method Bit#(8) constant;
    method Nibbles typedOut;
endinterface

// One writer: the typed register and the plain register are written with
// the same constant value. Only the typed register has the struct type.
(* synthesize *)
module mkConstantArgument(ConstantPort);
    Reg#(Nibbles) typed <- mkReg(Nibbles { upper: 0, lower: 0 });
    Reg#(Bit#(8)) plain <- mkReg(0);
    method Action setA();
        typed <= Nibbles { upper: 4'h5, lower: 4'hA };
    endmethod
    method Action setB(Nibbles v);
        noAction;
    endmethod
    method Action setP();
        plain <= 8'h5A;
    endmethod
    method plainOut = plain;
    method constant = 8'h5A;
    method typedOut = typed;
endmodule

// Two writers: the input of the typed register is a mux with a constant arm.
(* synthesize *)
module mkConstantMux(ConstantPort);
    Reg#(Nibbles) typed <- mkReg(Nibbles { upper: 0, lower: 0 });
    Reg#(Bit#(8)) plain <- mkReg(0);
    method Action setA();
        typed <= Nibbles { upper: 4'h5, lower: 4'hA };
    endmethod
    method Action setB(Nibbles v);
        typed <= v;
    endmethod
    method Action setP();
        plain <= 8'h5A;
    endmethod
    method plainOut = plain;
    method constant = 8'h5A;
    method typedOut = typed;
endmodule

interface ConstantConditional;
    method Action go(Bool c, Bit#(8) x);
    method Action setP();
    method Bit#(8) plainOut;
    method Bit#(8) constant;
    method Nibbles typedOut;
endinterface

// One writer whose value is a conditional with a constant arm.
(* synthesize *)
module mkConstantConditional(ConstantConditional);
    Reg#(Nibbles) typed <- mkReg(Nibbles { upper: 0, lower: 0 });
    Reg#(Bit#(8)) plain <- mkReg(0);
    method Action go(Bool c, Bit#(8) x);
        Nibbles n = unpack(x);
        typed <= (c ? Nibbles { upper: 4'h5, lower: 4'hA } : n);
    endmethod
    method Action setP();
        plain <= 8'h5A;
    endmethod
    method plainOut = plain;
    method constant = 8'h5A;
    method typedOut = typed;
endmodule

endpackage

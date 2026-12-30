package MethodCopyTypes;

import RegFile::*;

typedef struct { Bit#(2) row; Bit#(2) column; } Cell deriving (Bits, Eq, Bounded);

interface MethodCopies;
    method Action load(Bit#(3) choice, Cell a, Cell b);
    method Bit#(8) result;
endinterface

// The method "sub" of a register file has five copies, and the import
// records the type of each address port under its numbered name. Six
// exclusive rules read through one copy, so its address is a mux. The
// addresses are computed: no pack or unpack of the same value is written.
(* synthesize *)
module mkMethodCopyTypes(MethodCopies);
    RegFile#(Cell, Bit#(8)) rf <- mkRegFileFull;
    Reg#(Bit#(3)) sel <- mkReg(0);
    Reg#(Cell) va <- mkReg(Cell { row: 0, column: 0 });
    Reg#(Cell) vb <- mkReg(Cell { row: 0, column: 0 });
    Reg#(Bit#(8)) out <- mkReg(0);
    function Cell turn(Cell x, Bit#(2) k) =
        Cell { row: x.column ^ k, column: x.row };
    rule r0 (sel == 0); out <= rf.sub(turn(va, 0)); endrule
    rule r1 (sel == 1); out <= rf.sub(turn(vb, 0)); endrule
    rule r2 (sel == 2); out <= rf.sub(turn(va, 1)); endrule
    rule r3 (sel == 3); out <= rf.sub(turn(vb, 1)); endrule
    rule r4 (sel == 4); out <= rf.sub(turn(va, 2)); endrule
    rule r5 (sel == 5); out <= rf.sub(turn(vb, 2)); endrule
    method Action load(Bit#(3) choice, Cell a, Cell b);
        sel <= choice; va <= a; vb <= b;
    endmethod
    method result = out;
endmodule

endpackage

// Ordinary local helper provisos that introduce a fresh local width variable
// (`Bits#(a, n)` inside a scope where `Bits#(a, sa)` is already given) are
// purely definitional of `n` and must not mark unannotated outer `let`
// variables untouchable (T0175).
function Bit#(sa) roundTripWithLocalHelper(a val) provisos (Bits#(a, sa));
    let sink = False;
    function Bit#(n) localPack(a x) provisos (Bits#(a, n));
        Bool chk = (sink == False);
        return chk ? pack(x) : 0;
    endfunction
    Bit#(sa) res = localPack(val);
    return (!sink) ? res : 0;
endfunction

(* synthesize *)
module sysTypeEqOuterLetHelperBSV(Empty);
    Reg#(Bool) done <- mkReg(False);
    rule check (!done);
        Bit#(8) out = roundTripWithLocalHelper(8'hA5);
        $display("out=%0h", out);
        done <= True;
        $finish(0);
    endrule
endmodule

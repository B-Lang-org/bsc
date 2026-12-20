import EqStr::*;

function Maybe#(NamedBox#(s2)) retagBSV(NamedBox#(s1) box);
    StrEq#(s1, s2) eq = eqStr;
    case (eq) matches
        tagged StrSame: return tagged Valid box;
        tagged StrDiff: return tagged Invalid;
    endcase
endfunction

(* synthesize *)
module sysEqStrBSV();
    Reg#(Bool) done <- mkReg(False);
    rule run (!done);
        NamedBox#("alpha") b = tagged NamedBox 55;
        Maybe#(NamedBox#("alpha")) mSame = retagBSV(b);
        Maybe#(NamedBox#("gamma")) mDiff = retagBSV(b);
        $display("same=%0d diff_valid=%0d",
                 unBox(fromMaybe(?, mSame)),
                 pack(isValid(mDiff)));
        done <= True;
        $finish(0);
    endrule
endmodule

import GadtEval::*;

function a evalBSV(Term#(a) t);
    case (t) matches
        tagged IntLit .n: return n;
        tagged BoolLit .b: return b;
        tagged AddTerm { _1: .x, _2: .y }: return evalBSV(x) + evalBSV(y);
        tagged IsZero .x: return (evalBSV(x) == 0);
        tagged IfTerm {.c, .th, .el}: return evalBSV(c) ? evalBSV(th) : evalBSV(el);
        tagged PairTerm { _1: .x, _2: .y }: return tuple2(evalBSV(x), evalBSV(y));
        tagged FstTerm .p: return tpl_1(evalBSV(p));
    endcase
endfunction

(* synthesize *)
module sysGadtEvalBSV();
    Reg#(Bool) done <- mkReg(False);
    rule run (!done);
        Term#(Int#(32)) t = tagged IfTerm (tuple3(
            tagged IsZero (tagged IntLit 0),
            tagged AddTerm { _1: tagged IntLit 19, _2: tagged IntLit 23 },
            tagged IntLit 0
        ));
        if (t matches tagged IfTerm {.cond, .*, .*} &&& evalBSV(cond))
            $display("bsv=%0d", evalBSV(t));
        done <= True;
        $finish(0);
    endrule
endmodule

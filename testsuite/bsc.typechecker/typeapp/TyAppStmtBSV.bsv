interface SinkIfc;
    method Action push(Bit#(8) val);
endinterface

module mkSink(Reg#(t) target, SinkIfc ifc) provisos (Bits#(t, 8));
    method Action push(Bit#(8) val);
        target <= unpack(val);
    endmethod
endmodule

module mkPlainReg#(parameter UInt#(8) initVal)(Reg#(UInt#(8)) ifc);
    Reg#(UInt#(8)) inner <- mkReg(initVal);
    return inner;
endmodule

module mkTypedParamReg#(parameter t initVal)(Reg#(t) ifc) provisos (Bits#(t, sz));
    Reg#(t) inner <- mkReg(initVal);
    return inner;
endmodule

function Action writeRegViaFn(Reg#(t) r, t val);
    action
        r <= val;
    endaction
endfunction

(* synthesize *)
module sysTyAppStmtBSV();
    Reg#(UInt#(8)) r1 <- mkReg(0);
    Reg#(Bit#(8)) r2 <- mkReg(0);
    Reg#(UInt#(8)) r_plain();
    mkPlainReg#(11) r_plain_inst(r_plain);
    Reg#(UInt#(8)) r_long();
    mkTypedParamReg#(type UInt#(8), type 8)#(19) r_long_inst(r_long);
    Reg#(UInt#(2)) step <- mkReg(0);

    SinkIfc sink();
    mkSink#(type Bit#(8)) sink_inst(r2, sink);

    rule s0 (step == 0);
        writeRegViaFn#(type UInt#(8))(r1, 33);
        sink.push(pack#(type Int#(8))(-5));
        step <= 1;
    endrule

    rule s1 (step == 1);
        $display("r1=%0d r2=%0h rp=%0d rl=%0d", r1, r2, r_plain, r_long);
        step <= 2;
        $finish(0);
    endrule
endmodule

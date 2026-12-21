package BitBlast;

// (* bit_blast *) keeps mkBitBlast with its usual ports and adds the
// wrapper mkBitBlastBB, which has a port for each bit of an input or output.
interface BitBlast;
    method Action put(Bit#(4) x, Bool flag);
    method Bit#(4) get;
    method Bool flag;
endinterface

(* synthesize, bit_blast *)
module mkBitBlast(BitBlast);
    Reg#(Bit#(4)) r <- mkReg(0);
    Reg#(Bool) f <- mkReg(False);

    method Action put(Bit#(4) x, Bool flag);
        r <= x + 1;
        f <= flag;
    endmethod
    method get = r;
    method flag = f;
endmodule

endpackage

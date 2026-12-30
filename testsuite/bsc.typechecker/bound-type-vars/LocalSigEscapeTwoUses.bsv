// As LocalSigEscape, with the local function used at two types: one
// register cannot hold both.
module mkLocalSigEscapeTwoUses(Empty);
   let r <- mkRegU;
   function Action wr(data_t v);
      action r <= v; endaction
   endfunction
   Reg#(Bit#(8)) q <- mkReg(0);
   rule go; wr(q + 1); endrule
   rule go2; wr(True); endrule
   rule show; Bit#(8) x = r; $display(x); endrule
endmodule

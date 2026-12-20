// The type variable of the local function's signature would have to be
// the type of the register, which is bound outside the function.
module mkLocalSigEscape(Empty);
   let r <- mkRegU;
   function Action wr(data_t v);
      action r <= v; endaction
   endfunction
   Reg#(Bit#(8)) q <- mkReg(0);
   rule go;
      wr(q + 1);
   endrule
   rule show;
      Bit#(8) x = r;
      $display(x);
   endrule
endmodule

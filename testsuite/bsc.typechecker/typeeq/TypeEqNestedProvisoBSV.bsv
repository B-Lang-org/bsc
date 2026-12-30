package TypeEqNestedProvisoBSV;

// A nested function with provisos and no TypeEq proviso is not a local
// equality scope: the type of a register declared outside it can still be
// inferred from its uses inside the function.

module mkNestedBits#(a init)(Reg#(a)) provisos (Bits#(a, sa));
   let r <- mkReg(0);
   function Action upd(b v) provisos (Bits#(b, sa));
      action
         r <= pack(v);
      endaction
   endfunction
   method Action _write(a x);
      upd(x);
   endmethod
   method a _read();
      return unpack(r);
   endmethod
endmodule

module mkNestedNum(Reg#(Bit#(n)));
   let cnt <- mkReg(0);
   function Action bump(Bit#(n) v, Bit#(ln1) i) provisos (Add#(n, 1, n1), Log#(n1, ln1));
      action
         cnt <= v;
      endaction
   endfunction
   method Action _write(Bit#(n) x);
      bump(x, 0);
   endmethod
   method Bit#(n) _read();
      return cnt;
   endmethod
endmodule

endpackage

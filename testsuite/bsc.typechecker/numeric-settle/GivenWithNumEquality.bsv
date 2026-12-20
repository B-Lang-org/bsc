package GivenWithNumEquality;

// The given Bits#(dataT, dataSz) satisfies the wanted
// Bits#(dataT, TAdd#(x, x)) if dataSz equals TAdd#(x, x).  Only the
// SAT solver can prove that equality, from the given Mul#(x, 2, dataSz).

function Bit#(TAdd#(x, x)) packAs(dataT d)
   provisos (Bits#(dataT, dataSz), Mul#(x, 2, dataSz));
   return pack(d);
endfunction

endpackage

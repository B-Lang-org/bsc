package LocalLetNumTautology;

// Implicitly typed local bindings whose numeric proviso can only be
// proven by the SAT solver.  No given is needed for the proof:
// Add#(n, n, TMul#(n, 2)) holds for every n.

function Bool sameAsDouble(Bit#(n) x, Bit#(TMul#(n, 2)) z);
   let y = ({x, x} == z);
   return y;
endfunction

// an explicitly typed binding inside an implicitly typed one
function Bool sameAsDoubleNested(Bit#(n) x, Bit#(TMul#(n, 2)) z);
   let y = begin
              Bool r = ({x, x} == z);
              r;
           end;
   return y;
endfunction

// the same in a rule
module mkLocalLetNumTautology#(parameter Bit#(n) init)
                              (Reg#(Bit#(TMul#(n, 2))));
   Reg#(Bit#(n)) half <- mkReg(init);
   Reg#(Bit#(TMul#(n, 2))) whole <- mkRegU;
   rule step;
      let same = (whole == {half, half});
      if (!same) whole <= {half, half};
   endrule
   return whole;
endmodule

endpackage

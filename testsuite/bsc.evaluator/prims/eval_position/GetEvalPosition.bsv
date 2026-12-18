// getEvalPosition gives the position of the expression that computes
// its argument.  The module reports four such positions as compiler
// messages, and the .exp file looks for them in the compiler output.

function String whereIs(a x);
   return printPosition(getEvalPosition(x));
endfunction

(* synthesize *)
module sysGetEvalPosition();
   Reg#(Bit#(8)) rg <- mkReg(0);

   // computed by an operator
   Bit#(8) sum = rg + 2;

   // computed by a library function
   Bit#(16) ext = zeroExtend(rg);

   // declared without a type
   let diff = rg - 4;

   messageM("sum: " + whereIs(sum));
   messageM("ext: " + whereIs(ext));
   messageM("diff: " + whereIs(diff));
   messageM("literal: " + whereIs(8'd5));

   rule step;
      rg <= sum + truncate(ext) + diff;
   endrule
endmodule

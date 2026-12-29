// The Verilog of a comparison of sizes that stays undecided must not depend
// on the order in which the compiler first meets the names of the sizes.
// SymTermOrderSwapBSV.bsv is this file with the two functions below, which
// have the names of two size parameters, in the other order: the generated
// module must be the same.

function Bit#(8) zqa(Bit#(8) x) = x;
function Bit#(8) zqb(Bit#(8) x) = x;

interface TermOrderIfc#(numeric type zqa, numeric type zqb, numeric type zqc);
   method Bit#(zqa) pa;
   method Bit#(zqb) pb;
   method Bit#(zqc) pc;
   method Bool lt;
endinterface

(* synthesize *)
module mkSymTermOrder(TermOrderIfc#(zqa, zqb, zqc));
   method pa = 0;
   method pb = 0;
   method pc = 0;
   method lt = (valueOf(zqa) + valueOf(zqb) + 3 < 2 * valueOf(zqc));
endmodule

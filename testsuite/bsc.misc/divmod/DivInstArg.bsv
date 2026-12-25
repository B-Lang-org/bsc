// A division whose operands are module parameters is not given a name
// of its own.  When it is the argument of a submodule instantiation,
// the generated C++ has the division inside the constructor argument.
// Check that path for operands of up to 64 bits and for wider ones,
// with a non-zero and a zero divisor.
//
// Bluesim only: the path is specific to that backend, and the zero
// divisors give x in Verilog.

interface DivInstArgVal;
   method UInt#(100) wide;
   method UInt#(32)  narrow;
endinterface

(* synthesize *)
module mkDivInstArgSub #(parameter UInt#(100) w, parameter UInt#(32) n)
                        (DivInstArgVal);
   method wide   = w;
   method narrow = n;
endmodule

(* synthesize *)
module mkDivInstArgMid #(parameter UInt#(100) x, parameter UInt#(100) y,
                         parameter UInt#(100) z,
                         parameter UInt#(32)  a, parameter UInt#(32)  b,
                         parameter UInt#(32)  c)
                        (Empty);

   // The arguments x, y, a and b are non-zero; z and c are zero.

   // As register reset values
   Reg#(UInt#(100)) wr  <- mkReg(x % y);
   Reg#(UInt#(100)) wrz <- mkReg(x % z);
   Reg#(UInt#(32))  nr  <- mkReg(a % b);
   Reg#(UInt#(32))  nrz <- mkReg(a % c);

   // As parameters of a synthesized submodule
   DivInstArgVal s  <- mkDivInstArgSub(x / y, a / b);
   DivInstArgVal sz <- mkDivInstArgSub(x / z, a / c);

   Reg#(Bool) done <- mkReg(False);

   rule show (!done);
      $display("wide    %h %h", s.wide, wr);
      $display("wide0   %h %h", sz.wide, wrz);
      $display("narrow  %h %h", s.narrow, nr);
      $display("narrow0 %h %h", sz.narrow, nrz);
      done <= True;
   endrule

   rule quit (done);
      $finish(0);
   endrule

endmodule

(* synthesize *)
module sysDivInstArg();
   Empty mid <- mkDivInstArgMid(633825300114114700748351615033,
                                1099511627779, 0, 123456, 7, 0);
endmodule

// A remainder by a constant power of two is turned into a bit
// selection by the compiler.  The dividend and the divisor of primRem
// can have different widths, so the dividend can have fewer bits than
// the selection would take.  That used to be a compile-time error.

module sysRemPowerOfTwo();

Reg#(Bit#(4))  a4  <- mkReg(11);
Reg#(Bit#(5))  a5  <- mkReg(27);
Reg#(Bit#(8))  a8  <- mkReg(203);
Reg#(Bit#(16)) a16 <- mkReg(51915);

Reg#(Bool) done <- mkReg(False);

rule test (!done);
  // fewer bits than the selection: the result is the whole dividend
  $display("4 %% 32   %h", primRem(a4, 8'd32));
  $display("4 %% 128  %h", primRem(a4, 8'd128));
  // exactly as many bits as the selection
  $display("5 %% 32   %h", primRem(a5, 8'd32));
  // more bits than the selection
  $display("8 %% 32   %h", primRem(a8, 8'd32));
  // more bits than the divisor
  $display("16 %% 32  %h", primRem(a16, 8'd32));
  done <= True;
endrule

rule quit (done);
  $finish(0);
endrule

endmodule

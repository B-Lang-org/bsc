// A hand-written top module that displays two macros, which the test
// defines on the bsc link command line with values that contain spaces.
module tbDefineWords(CLK,
                     RST_N);
  input  CLK;
  input  RST_N;

  always @(posedge CLK)
  begin
    $display("width %0d", `WIDTH);
    $display("%s", `MSG);
    $finish(32'd0);
  end
endmodule

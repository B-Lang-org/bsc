// Switch VCD target files while dumping is active, restart after a file
// size limit stop, and survive a failed $dumpfile("") while enabled.
(* synthesize *)
module sysVCDSwitch ();
   Reg#(Bit#(8)) cnt <- mkReg(0);

   rule tick;
      cnt <= cnt + 1;
   endrule

   rule start1 (cnt == 1);
      $dumpfile("vcd_switch_1.vcd");
      $dumpvars;
   endrule

   rule switch2 (cnt == 4);
      $dumpfile("vcd_switch_2.vcd");
   endrule

   rule limit2 (cnt == 6);
      $dumplimit(1);
   endrule

   rule restart3 (cnt == 9);
      $dumpfile("vcd_switch_3.vcd");
      $dumpvars;
   endrule

   rule failOpen (cnt == 12);
      // Opening an empty path fails while dumping is enabled; subsequent
      // cycles must run cleanly with VCD disabled.
      $dumpfile("");
   endrule

   rule restart4 (cnt == 15);
      $dumpfile("vcd_switch_4.vcd");
      $dumpvars;
   endrule

   rule done (cnt == 18);
      $finish(0);
   endrule
endmodule

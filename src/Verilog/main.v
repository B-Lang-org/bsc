
`ifdef BSV_NO_MAIN_V
`else

`ifdef BSV_ASSIGNMENT_DELAY
`else
  `define BSV_ASSIGNMENT_DELAY
`endif

`ifdef BSV_POSITIVE_RESET
  `define BSV_RESET_VALUE 1'b1
  `define BSV_RESET_EDGE posedge
`else
  `define BSV_RESET_VALUE 1'b0
  `define BSV_RESET_EDGE negedge
`endif

`ifdef BSV_RESET_NAME
`else
 `define BSV_RESET_NAME RST_N
`endif

`ifdef BSV_TIMESCALE
 `timescale `BSV_TIMESCALE
`endif

module main();

   reg CLK;
   // reg CLK_GATE;
   reg RST;
   reg [31:0] cycle;
   reg        do_vcd;
   reg        do_fsdb;
   reg        do_fst;
   reg        do_cycles;

   `TOP top(.CLK(CLK), /* .CLK_GATE(CLK_GATE), */ .`BSV_RESET_NAME(RST));

// For Sce-Mi linkage, insert code here
`ifdef BSV_SCEMI_LINK
`include `BSV_SCEMI_LINK
`endif

`ifdef BSV_DUMP_LEVEL
`else
 `define BSV_DUMP_LEVEL 0
`endif

`ifdef BSV_DUMP_TOP
`else
 `define BSV_DUMP_TOP main
`endif

   reg [8*256:1] filename;        // VCD dump file
   reg [8*256:1] fst_filename;    // FST dump file
   reg [8*256:1] fsdb_filename;   // FSDB dump file

   initial begin
      // CLK_GATE = 1'b1;
      // CLK = 1'b0;    // This line will cause a neg edge of clk at t=0!
      // RST = !`BSV_RESET_VALUE'b0;  // This needs #0, to allow always blocks to wait
      cycle = 0;

      do_vcd    = $test$plusargs("bscvcd") ;
      do_fst    = $test$plusargs("bscfst") ;
      do_fsdb   = $test$plusargs("bscfsdb") ;
      do_cycles = $test$plusargs("bsccycle") ;

      if ($value$plusargs("bscvcd=%s", filename))
	do_vcd = 1; // avoids bug in cvc
      else if (do_vcd)
	filename = "dump.vcd";

      if ($value$plusargs("bscfst=%s", fst_filename))
	do_fst = 1;
      else if (do_fst)
	fst_filename = "dump.fst";

      if ($value$plusargs("bscfsdb=%s", fsdb_filename))
	do_fsdb = 1; // avoids bug in cvc
      else if (do_fsdb)
	fsdb_filename = "dump.fsdb";

      // A dump trigger is compiled in only for a format that the simulation
      // was built for (bsc -dump-formats); a request for another format is
      // reported and nothing is dumped.
      //  - VCD is compiled in unless BSC_NO_VCD or BSC_NO_DUMP is defined
      //    (bsc defines them when vcd, or every format, is deselected), so a
      //    harness built without these macros dumps VCD as it always has.
      //  - FST is compiled in when BSC_FST is defined, and FSDB when BSC_FSDB
      //    is defined.  A simulator build script defines these, and only for
      //    a simulator that can write the format (FSDB needs the Verdi PLI).
`ifdef BSC_NO_DUMP
      if (do_vcd || do_fst || do_fsdb)
	$display("ERROR: %m was built with -dump-formats none; no waveform dumping is available");
`else

`ifdef BSC_FSDB
      if (do_fsdb) begin
         $fsdbDumpfile(fsdb_filename);
         $fsdbDumpvars(`BSV_DUMP_LEVEL, `BSV_DUMP_TOP);
      end
`else
      if (do_fsdb)
	$display("ERROR: %m was not built with FSDB support (rebuild with -dump-formats fsdb, on a simulator that can write FSDB)");
`endif

      // VCD and FST share $dumpfile/$dumpvars, so one run writes at most one
      // of them: FST takes precedence if both are requested.
`ifdef BSC_FST
      if (do_fst) begin
         $dumpfile(fst_filename);
         $dumpvars(`BSV_DUMP_LEVEL, `BSV_DUMP_TOP);
      end
`else
      if (do_fst) begin
	 $display("ERROR: %m was not built with FST support (rebuild with -dump-formats fst, on a simulator that can write FST)");
	 do_fst = 0;
      end
`endif

`ifdef BSC_NO_VCD
      if (do_vcd)
	$display("ERROR: %m was not built with VCD support (rebuild with -dump-formats vcd)");
`else
      if (do_vcd && do_fst)
	$display("ERROR: %m cannot dump VCD and FST in the same run; dumping FST only");
      else if (do_vcd) begin
         $dumpfile(filename);
         $dumpvars(`BSV_DUMP_LEVEL, `BSV_DUMP_TOP);
      end
`endif

`endif // !BSC_NO_DUMP

      #0
      RST = `BSV_RESET_VALUE;
      #1;
      CLK = 1'b1;
      // $display("reset");
      #1;
      RST = !`BSV_RESET_VALUE;
      // $display("reset done");
      //  #200010;
      //  $finish;
   end

`ifndef NO_CLOCK // for cosim
   always
     begin
        #1
        if (do_cycles)
          $display("cycle %0d", cycle) ;
        cycle = cycle + 1 ;
        #4;
        CLK = 1'b0 ;
        #5;
        CLK = 1'b1 ;
     end // always begin
`endif //  `ifndef NO_CLOCK


endmodule

`endif

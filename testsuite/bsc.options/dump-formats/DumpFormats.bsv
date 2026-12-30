// A design for the -dump-formats tests.  The submodule is synthesized,
// so that a Bluesim link has a module object that it can reuse.

interface DumpFormatsSub;
   method UInt#(8) value();
endinterface

(* synthesize *)
module mkDumpFormatsSub (DumpFormatsSub);
   Reg#(UInt#(8)) count <- mkReg(0);

   rule incr;
      count <= count + 1;
   endrule

   method value = count;
endmodule

(* synthesize *)
module sysDumpFormats ();
   DumpFormatsSub sub <- mkDumpFormatsSub;

   rule done (sub.value == 12);
      $display("count = %0d", sub.value);
      $finish(0);
   endrule
endmodule

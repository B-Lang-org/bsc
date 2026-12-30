// A module whose name is too long for a file name: BSC shortens the
// name of its .v file, so a simulator cannot find the file by the
// module's name

(* synthesize *)
module mkVRegenLongabcdefghijabcdefghijabcdefghijabcdefghijabcdefghijabcdefghijabcdefghijabcdefghijabcdefghijxyz(Empty);
   rule done;
      $display("long name");
      $finish(0);
   endrule
endmodule

(* synthesize *)
module sysVRegenLong(Empty);
   Empty sub <- mkVRegenLongabcdefghijabcdefghijabcdefghijabcdefghijabcdefghijabcdefghijabcdefghijabcdefghijabcdefghijxyz;
endmodule

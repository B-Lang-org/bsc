// Two models for one SystemC program, each with its own dump file.

module mkCounter#(String file)(Empty);
   Reg#(Bit#(8)) counter <- mkReg(0);
   Reg#(Bool) dumping <- mkReg(False);

   rule start (!dumping);
      $dumpfile(file);
      $dumpvars;
      dumping <= True;
   endrule

   rule count;
      counter <= counter + 1;
   endrule
endmodule

(* synthesize *)
module mkFstSystemC1(Empty);
   mkCounter("mkFstSystemC1.fst");
endmodule

(* synthesize *)
module mkFstSystemC2(Empty);
   mkCounter("mkFstSystemC2.fst");
endmodule

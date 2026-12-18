// A small design for the dump file argument of a generated simulation
(* synthesize *)
module sysDumpNamedFile(Empty);
  Reg#(UInt#(8)) count <- mkReg(0);

  rule step;
    count <= count + 1;
    if (count == 5) $finish(0);
  endrule
endmodule

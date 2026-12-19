typedef struct {
   function Bit#(sa) wrap(a x) provisos (Bits#(a, sa));
} Tech;

function ActionValue#(Tech) mkTech();
   actionvalue
      return Tech { wrap: pack };
   endactionvalue
endfunction

(* synthesize *)
module sysHRLetSeqPatBSV();
   rule run;
      match Tech { wrap: .w } <- mkTech();
      Tech t0 = Tech { wrap: pack };
      match Tech { wrap: .w2 } = t0;
      UInt#(8) u = 8'hAB;
      $display("w1=%0h w8=%0h w2=%0h", w(True), w(u), w2(False));
      $finish(0);
   endrule
endmodule

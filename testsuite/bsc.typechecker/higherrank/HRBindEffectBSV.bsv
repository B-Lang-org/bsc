typedef struct {
   function Bit#(sa) wrap(a x) provisos (Bits#(a, sa));
   function b twice(b x) provisos (Arith#(b));
} Tech;

function b double(b x) provisos (Arith#(b));
   return x + x;
endfunction

function ActionValue#(Tech) mkTech();
   actionvalue
      $display("mkTech");
      return Tech { wrap: pack, twice: double };
   endactionvalue
endfunction

(* synthesize *)
module sysHRBindEffectBSV();
   rule run;
      match Tech { wrap: .w, twice: .d } <- mkTech();
      Bit#(4) x4 = 3;
      Bit#(8) x8 = 100;
      $display("w1=%0h w8=%0h d4=%0d d8=%0d", w(True), w(8'hCD), d(x4), d(x8));
      $finish(0);
   endrule
endmodule

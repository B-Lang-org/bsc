// A small size that gives a width which Bluesim cannot hold: a register of
// 2^40 bits inside the parameterized module.
interface WideSpecIfc#(numeric type w);
   method Bit#(1) low;
endinterface

(* synthesize *)
module mkWideSpec(WideSpecIfc#(w));
   Reg#(Bit#(TExp#(w))) big <- mkReg(0);
   rule step;
      big <= big + 1;
   endrule
   method low = big[0];
endmodule

(* synthesize *)
module sysBadWideSpecBSV(Empty);
   WideSpecIfc#(40) h <- mkWideSpec;
   rule r;
      $display("%b", h.low);
      $finish(0);
   endrule
endmodule

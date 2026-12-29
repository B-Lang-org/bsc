import Assert::*;

(* synthesize *)
module sysUnicodeAssert();
   Reg#(Bit#(8)) count <- mkReg(0);
   rule step;
      dynamicAssert(count < 200, "count — too high");
      count <= count + 1;
   endrule
endmodule

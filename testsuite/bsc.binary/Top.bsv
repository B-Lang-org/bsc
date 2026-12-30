import Mid::*;

(* synthesize *)
module mkA(Value);
   let b <- mkB;
   return b;
endmodule

(* synthesize *)
module mkB(Value);
   let c <- mkC;
   return c;
endmodule

(* synthesize *)
module mkC(Value);
   let m <- mkMid;
   return m;
endmodule

(* synthesize *)
module [Module] mkEmpty(Empty);
endmodule

(* synthesize *)
module mkLeaf(Value);
   method value = 7;
endmodule

// mkInner and mkNode are mutually recursive, but elaboration terminates.
module mkNode#(Integer n)(Value);
   if (n == 0) begin
      let leaf <- mkLeaf;
      return leaf;
   end
   else begin
      let inner <- mkInner;
      return inner;
   end
endmodule

(* synthesize *)
module mkInner(Value);
   let node <- mkNode(0);
   return node;
endmodule

(* synthesize *)
module sysTop(Empty);
   let a <- mkA;
   let e <- mkEmpty;
   let node <- mkNode(1);
   rule check;
      $display("%0d %0d", a.value, node.value);
      $finish(0);
   endrule
endmodule

interface Leaf;
   method Bit#(8) read();
endinterface

interface Tree;
   interface Leaf child;
   interface Leaf other;
   method Bit#(8) top();
endinterface

(* synthesize *)
module mkInterfaceUninitErr1();

   Tree foo;
   foo.child.read = 17;

   rule test;
      $display(foo.other.read, foo.top);
      $finish(0);
   endrule

endmodule

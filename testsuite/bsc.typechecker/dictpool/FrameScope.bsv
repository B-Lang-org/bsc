package FrameScope;

// Nested and sibling bindings demanding the same closed dictionaries
// each materialize their own dictionary bindings in letseq scope when
// answered by the package dictionary pool.

function Bit#(8) packer(UInt#(8) x);
  function Bit#(8) inner1(UInt#(8) a) = pack(a);
  function Bit#(8) inner2(UInt#(8) a);
    function Bit#(8) innermost(UInt#(8) b) = pack(b) + 1;
    return innermost(a);
  endfunction
  return inner1(x) ^ inner2(x);
endfunction

(* synthesize *)
module mkFrameScope();
  rule r;
    UInt#(8) v = 42;
    $display(packer(v), pack(v));
  endrule
endmodule
endpackage

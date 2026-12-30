package UnboundQualBloogleBsv;

function Bit#(8) unboundQualBsv(List#(Bit#(8)) xs);
   return List::head(xs);
endfunction

endpackage

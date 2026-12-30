typedef struct {
   function a ident(a x);
} PolyId;

function Tuple2#(Bool, Bit#(8)) applyBoth(PolyId p);
   case (p) matches
      PolyId { ident: .f }: return tuple2(f(True), f(8'hA5));
   endcase
endfunction

(* synthesize *)
module sysHRPatStructBSV();
   rule run;
      function a idFn(a x) = x;
      PolyId p = PolyId { ident: idFn };
      match {.b, .v} = applyBoth(p);
      $display("b=%0d v=%0h", b, v);
      $finish(0);
   endrule
endmodule

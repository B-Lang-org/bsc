typedef struct {
   function a ident(a x);
} PolyId;

function a idFn(a x);
   return x;
endfunction

// a pattern in a condition keeps the type of a polymorphic member
function Bit#(9) useGuard(PolyId p);
   if (p matches PolyId { ident: .f })
      return { pack(f(True)), f(8'h5A) };
   else
      return 0;
endfunction

(* synthesize *)
module sysHRPatGuardBSV();
   Reg#(Bool) r <- mkReg(True);
   PolyId p0 = PolyId { ident: idFn };
   rule run (r &&& p0 matches PolyId { ident: .g });
      $display("u=%0h g1=%0d g8=%0h", useGuard(p0), g(r), g(8'h77));
      $finish(0);
   endrule
endmodule

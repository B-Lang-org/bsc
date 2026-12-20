function Bool asBool(a x) provisos (TypeEq#(a, Bool));
   return !x;
endfunction

function Bit#(8) asByte(Bit#(n) x) provisos (TypeEq#(n, 8));
   return x;
endfunction

(* synthesize *)
module sysTypeEqWantedBSV();
   rule run;
      Bool b = asBool(False);
      Bit#(8) v = asByte(8'h3C);
      $display("b=%0d v=%0h", b, v);
      $finish(0);
   endrule
endmodule

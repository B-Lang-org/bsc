typedef union tagged {
   struct {
      function Bit#(sa) run(a x) provisos (Bits#(a, sa));
      Bit#(4) tag;
   } NamedHR;
} BoxHR;

function Tuple3#(Bit#(1), Bit#(8), Bit#(4)) useBox(BoxHR b);
   case (b) matches
      tagged NamedHR { run: .f, tag: .t }:
         return tuple3(f(True), f(8'h5A), t);
   endcase
endfunction

(* synthesize *)
module sysHRPatConBSV();
   rule go;
      BoxHR b = tagged NamedHR { run: pack, tag: 4'hC };
      match {.b1, .b8, .t} = useBox(b);
      $display("b1=%0h b8=%0h t=%0h", b1, b8, t);
      $finish(0);
   endrule
endmodule

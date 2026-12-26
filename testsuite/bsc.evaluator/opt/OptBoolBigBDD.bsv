// In the variable order bsc uses here, every x precedes every y, so the
// BDD for f has 65534 nodes and building the BDD for g numbers nodes past
// 65535.  BDD node numbers must stay distinct in the unique table there.
function Bool f(Bit#(32) r);
   Bool any_x = False;
   Bool all_y = True;
   for (Integer i = 0; i < 15; i = i + 1) begin
      Bool x = unpack(r[2 + i]);
      Bool y = unpack(r[17 + i]);
      any_x = any_x || x;
      all_y = all_y && (!x || y);
   end
   return any_x && all_y;
endfunction

(* synthesize *)
module sysOptBoolBigBDD();
   Reg#(Bit#(32)) r <- mkReg(32'h00020007);
   Reg#(Bool) w <- mkReg(True);
   Reg#(UInt#(2)) n <- mkReg(0);

   Bool s = unpack(r[0]);
   Bool v = unpack(r[1]);
   Bool g = (!s && !v) || (s && (v && f(r)));
   // !s || v, written as two clauses so that ITransform's own
   // simplification leaves g for the BDD-based one
   Bool h = (v || !s || w) && (v || !s || !w);

   rule check;
      // g implies h, so this is !s || v
      if (g || h)
         $display("%h True", r);
      else
         $display("%h False", r);
      case (n)
         0: r <= 32'h00020005;
         1: r <= 32'h00020004;
         2: $finish(0);
      endcase
      n <= n + 1;
   endrule
endmodule

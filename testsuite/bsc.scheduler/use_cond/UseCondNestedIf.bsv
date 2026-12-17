import RegFile :: *;

// "reader" calls rf.sub(addr) under p when s and under q when !s, so it
// uses rf.sub when (s && p) || (!s && q).  "writer" fires when
// !s && !p && q, so the two rules conflict (sub SB upd, but
// out._read SB out._write) and must not fire in the same cycle.

typedef Bit#(8) Data;

(* synthesize *)
module sysUseCondNestedIf();
   RegFile#(Bit#(2), Data) rf <- mkRegFileFull;

   Reg#(UInt#(4)) cycle <- mkReg(0);
   Reg#(Bool) s <- mkReg(False);
   Reg#(Bool) p <- mkReg(False);
   Reg#(Bool) q <- mkReg(True);
   Reg#(Bit#(2)) addr <- mkReg(0);

   Reg#(Data) out <- mkReg(0);
   Reg#(Data) wrote <- mkReg(0);
   Reg#(Bool) wFired <- mkReg(False);
   Reg#(Bool) rFired <- mkReg(False);

   rule count;
      cycle <= cycle + 1;
   endrule

   rule init (cycle == 0);
      rf.upd(addr, 10);
   endrule

   rule writer (cycle == 1 && !s && !p && q);
      Data v = out + 42;
      rf.upd(addr, v);
      wrote <= v;
      wFired <= True;
   endrule

   rule reader (cycle == 1);
      out <= s ? (p ? rf.sub(addr) : 1) : (q ? rf.sub(addr) : 2);
      rFired <= True;
   endrule

   rule check (cycle == 2);
      if (wFired && rFired)
         $display("UNSOUND: reader read %0d, writer stored %0d", out, wrote);
      else
         $display("writer fired: %b, reader fired: %b", wFired, rFired);
      $finish(0);
   endrule

endmodule

// Signed values shifted right by at least their width.  The compiler folds
// the shifts of the constants; the simulator does the shifts of the registers.
(* synthesize *)
module sysArithShiftConst();
   Reg#(Int#(8)) rn <- mkReg(-8);
   Reg#(Int#(8)) rp <- mkReg(8);
   Reg#(Bit#(8)) sh <- mkReg(200);

   rule show;
      Int#(8)  kn   = -8;
      Int#(8)  kp   = 8;
      Int#(70) kn70 = -8;
      $display("constant: %h %h %h %h", pack(kn >> 200), pack(kn >> 8), pack(kn >> 7), pack(kp >> 200));
      $display("register: %h %h %h %h", pack(rn >> 200), pack(rn >> 8), pack(rn >> 7), pack(rp >> 200));
      $display("count:    %h %h", pack(rn >> sh), pack(rp >> sh));
      $display("wide:     %h %h", pack(kn70 >> 70), pack(kn70 >> 3));
      $finish(0);
   endrule
endmodule

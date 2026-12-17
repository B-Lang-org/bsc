
import "BVI" VMod =
module mkMod (Reg#(Bool));

   method _write (D_IN) enable (EN);
   method Q_OUT _read;

   schedule _write SBR _write;
   schedule _read CF _read;
   // a method named twice in one list, which is the same relationship
   schedule (_read, _read) SB (_write, _write);
endmodule

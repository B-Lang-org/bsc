// An imported C function whose object file has the base name of the header
// that the Bluesim link generates (imported_BDPI_functions.h).
import "BDPI" function Bit#(32) spec_bdpi_addone(Bit#(32) x);

(* synthesize *)
module sysSpecBdpiObjBSV(Empty);
   rule r;
      $display("v=%0d", spec_bdpi_addone(41));
      $finish(0);
   endrule
endmodule

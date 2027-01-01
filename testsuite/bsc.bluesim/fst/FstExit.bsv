// Imported C code ends the process without $finish.
import "BDPI" function Action c_exit();

(* synthesize *)
module sysFstExit(Empty);
   Reg#(Bit#(8)) counter <- mkReg(0);

   rule count;
      counter <= counter + 1;
      if (counter == 20) c_exit;
   endrule
endmodule

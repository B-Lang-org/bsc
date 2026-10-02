// Each call of a function gives a new value, also when the function is a
// definition without arguments whose ActionValue is made outside its body.
import "BDPI" function ActionValue#(Bit#(32)) next_count();

typedef function ActionValue#(Bit#(32)) f(Bool x) Fn;

function Fn mkFn(Integer k);
   ActionValue#(Bit#(32)) av = next_count;
   function ActionValue#(Bit#(32)) g(Bool b);
      if (b) return av;
      else return (actionvalue
                      let v <- av;
                      return v + fromInteger(k);
                   endactionvalue);
   endfunction
   return g;
endfunction

Fn getNext = mkFn(100);

(* synthesize *)
module sysSharedActionValue(Empty);
   rule go;
      let x <- getNext(True);
      let y <- getNext(True);
      let z <- getNext(False);
      $display("x=%0d y=%0d z=%0d", x, y, z);
      $finish(0);
   endrule
endmodule

// An ActionValue method returns the value of a task directly.  Its result
// port is renamed, and its enable port has the name of the method.  Path
// analysis has to connect the task to the result port of the method, and not
// to the input port that has the name of the method.

interface FmtIfc;
   (* result = "FMT_OUT", enable = "fmt" *)
   method ActionValue#(Bit#(32)) fmt(Bit#(32) x);
endinterface

(* synthesize *)
module mkTaskValueMethodPortNames (FmtIfc);
   method ActionValue#(Bit#(32)) fmt(Bit#(32) x);
      Bit#(32) s <- $swriteAV("%0d", x);
      return s;
   endmethod
endmodule

import Vector::*;

// next_value returns 1, 2, 3, ...
import "BDPI" function ActionValue#(Bit#(32)) next_value();

// These functions perform one ActionValue more than once.  Each time is a
// separate call, with its own result.

function ActionValue#(Bit#(32)) both(ActionValue#(Bit#(32)) av) =
   actionvalue
      let a <- av;
      let b <- av;
      return (a << 8) + b;
   endactionvalue;

// The first result is used between the two calls
function ActionValue#(Bit#(32)) show_both(ActionValue#(Bit#(32)) av) =
   actionvalue
      let a <- av;
      $display("first %0d", a);
      let b <- av;
      $display("second %0d", b);
      return (a << 8) + b;
   endactionvalue;

(* synthesize *)
module mkBDPIActionValueTwice ();
   Reg#(Bit#(3)) step <- mkReg(0);

   rule count;
      step <= step + 1;
   endrule

   rule r0 (step == 0);
      let x <- both(next_value);
      $display("both %h", x);
   endrule

   rule r1 (step == 1);
      let x <- show_both(next_value);
      $display("show_both %h", x);
   endrule

   rule r2 (step == 2);
      Vector#(3, Bit#(32)) v <- replicateM(next_value);
      $display("replicateM %0d %0d %0d", v[0], v[1], v[2]);
   endrule

   // one call, in either arm
   rule r3 (step == 3);
      let x <- (step[0] == 1) ? next_value : both(next_value);
      $display("if %0d", x);
   endrule

   rule r4 (step == 4);
      $finish(0);
   endrule
endmodule

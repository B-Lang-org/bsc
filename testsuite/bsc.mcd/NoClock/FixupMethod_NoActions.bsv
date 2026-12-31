// An Action method without actions loses nothing when it has no clock to
// default to, so it is not reported; an ActionValue method is reported,
// since its return value is lost

interface Ifc;
   method Action poke();
   method ActionValue#(Bit#(4)) get();
endinterface

(* synthesize, no_default_clock *)
module sysFixupMethod_NoActions(Ifc);
   method Action poke();
      noAction;
   endmethod

   method ActionValue#(Bit#(4)) get();
      return 5;
   endmethod
endmodule

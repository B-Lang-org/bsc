package DummyDriverOrphanBSV;

import GetPut::*;
import DummyDriver::*;

// The library typeclass DummyDriver is declared orphan, so that a stub can
// be defined for an interface of another package (this is the example in
// DummyDriver.bsv)
instance orphan DummyDriver#(Get#(t)) provisos(Bits#(t,st));
   module mkStub(Get#(t) ifc);
      method ActionValue#(t) get() if (False);
         return ?;
      endmethod
   endmodule
endinstance

endpackage

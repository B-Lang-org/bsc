package DummyDriver ;

import Vector::*;

// DummyDriver package
// This package provides a typeclass DummyDriver#(t)
// which is used to provide a dummy stub supplying some interface.

// Example -- a dummy driver for a Get interface.
// This is a module which provides a Get interface that is
// never ready.
//
// instance orphan DummyDriver#(Get#(t)) provisos(Bits#(t,st));
//    module mkStub(Get#(t) ifc);
//      method ActionValue#(t) get() if (False);
//        return ?;
//      endmethod
//    endmodule
// endinstance

// Declared orphan: users define instances for interfaces from other
// packages, as in the Get example above
typeclass orphan DummyDriver#(type i);
  module mkStub(i ifc);
endtypeclass

instance DummyDriver#(Vector#(n,i))
   provisos (DummyDriver#(i));
   module mkStub(Vector#(n,i) ifc);
      Vector#(n,i) _vifc <- replicateM(mkStub);
      return _vifc;
   endmodule
endinstance

endpackage: DummyDriver

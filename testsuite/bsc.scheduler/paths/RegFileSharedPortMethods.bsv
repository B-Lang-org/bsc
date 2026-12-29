import RegFile::*;

interface SharedPortMethodsIfc;
   method Action setm(Bit#(4) x);
   method Bit#(4) readA;
   method Bit#(4) readB(Bit#(4) b);
endinterface

// The two value methods are never ready together, so their reads share a
// port of the memory.  The ready of a method selects the address of that
// port, and the ready depends on the enable of setm.
(* synthesize *)
module mkRegFileSharedPortMethods(SharedPortMethodsIfc);
   RegFile#(Bit#(4), Bit#(4)) rf <- mkRegFileFull;
   RWire#(Bit#(4)) rw <- mkRWire;
   Reg#(Bit#(4)) z <- mkReg(3);

   method Action setm(Bit#(4) x);
      rw.wset(x);
   endmethod

   method Bit#(4) readA if (isValid(rw.wget));
      return rf.sub(z);
   endmethod

   method Bit#(4) readB(Bit#(4) b) if (!isValid(rw.wget));
      return rf.sub(b);
   endmethod
endmodule

interface SharedPortSelectorIfc;
   method Action setm(Bit#(4) x);
   method Bit#(4) readA;
   method Bit#(4) readB;
endinterface

// As above, but neither read has an argument: the enable of setm reaches
// the results only through the selector of the address.
(* synthesize *)
module mkRegFileSharedPortSelector(SharedPortSelectorIfc);
   RegFile#(Bit#(4), Bit#(4)) rf <- mkRegFileFull;
   RWire#(Bit#(4)) rw <- mkRWire;
   Reg#(Bit#(4)) z1 <- mkReg(3);
   Reg#(Bit#(4)) z2 <- mkReg(5);

   method Action setm(Bit#(4) x);
      rw.wset(x);
   endmethod

   method Bit#(4) readA if (isValid(rw.wget));
      return rf.sub(z1);
   endmethod

   method Bit#(4) readB if (!isValid(rw.wget));
      return rf.sub(z2);
   endmethod
endmodule

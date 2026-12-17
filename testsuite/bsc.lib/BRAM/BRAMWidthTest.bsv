import BRAM::*;
import BRAMCore::*;
import GetPut::*;
import ClientServer::*;
import StmtFSM::*;
import Clocks::*;

function BRAMRequest#(a, b) makeRequest(Bool write, a addr, b data);
   return BRAMRequest{
                      write: write,
                      responseOnWrite:False,
		      address: addr,
		      datain: data
		      };
endfunction

function BRAMRequestBE#(a, b, n) makeRequestBE(Bit#(n) write, a addr, b data);
   return BRAMRequestBE{
			writeen: write,
                        responseOnWrite:False,
			address: addr,
			datain: data
			};
endfunction

// Test that DefaultValue or Eq instances are NOT required.
typedef struct {
   Bit#(8)  b8;
   } B8
deriving(Bits);


(* synthesize *)
module sysBRAMWidthTest();

   // Wide BE (more than 64 write enables) instantiates the enables as WideData
   BRAM1PortBE#(Bit#(8), Bit#(520), 65) dut0 <- mkBRAM1ServerBE(defaultValue);

   BRAM_DUAL_PORT_BE#(Bit#(4), Bit#(520), 65) ram <- mkBRAMCore2BE(10, False);
   Bit#(65) highByte = 1 << 64;
   let inReset <- isResetAssertedDirect;

   // The FSM can issue a request before its first reset edge.
   function Action outOfBounds(BRAM_PORT_BE#(Bit#(4), Bit#(520), 65) port,
                               Bit#(65) mask, Bit#(4) addr);
      action
         if (!inReset) port.put(mask, addr, 0);
      endaction
   endfunction

   Stmt test =
   seq
      delay(10);
      dut0.portA.request.put(makeRequestBE(2, 8'hFF, 0));
      dut0.portA.request.put(makeRequestBE(1, 8'hFE, 0));
      dut0.portA.request.put(makeRequestBE(0, 8'hFF, ?));
      action
	 let data <- dut0.portA.response.get;
	 $display("%h", data);
      endaction

      // Read via the other port so write-first data cannot hide a lost write.
      action
         ram.a.put('1, 0, 1);
         ram.b.put('1, 1, 2);
      endaction
      action
         ram.a.put(highByte, 0, 520'h35 << 512);
         ram.b.put(highByte, 1, 520'h97 << 512);
      endaction
      action
         ram.a.put(0, 1, ?);
         ram.b.put(0, 0, ?);
      endaction
      action
         if (ram.a.read == {8'h97, 512'd2} && ram.b.read == {8'h35, 512'd1})
            $display("Both ports read back byte 64 and preserved the low bytes");
         else
            $display("Unexpected data: A=%h B=%h", ram.a.read, ram.b.read);
      endaction

      // Only Bluesim diagnoses these accesses. Do not use the returned data.
      outOfBounds(ram.a, highByte, 10);
      outOfBounds(ram.a, 0, 10);
      outOfBounds(ram.b, highByte, 11);
      outOfBounds(ram.b, 0, 11);
   endseq;

   mkAutoFSM(test);

endmodule

interface PartialWord;
  method Bit#(95) combine(Bit#(31) hi, Bit#(64) lo);
  method Bit#(31) readHigh(Bit#(95) value);
  method Bit#(31) readAcrossWords(Bit#(95) value);
endinterface

(* synthesize *)
module mkPartialWord(PartialWord);
  method Bit#(95) combine(Bit#(31) hi, Bit#(64) lo) = {hi, lo};
  method Bit#(31) readHigh(Bit#(95) value) = value[94:64];
  method Bit#(31) readAcrossWords(Bit#(95) value) = value[61:31];
endmodule

// Its parameter is passed by value, so constructing it frees a three-word
// value with every bit set.
(* synthesize *)
module mkAllOnes#(parameter Bit#(96) fill)(Empty);
  Reg#(Bit#(96)) r <- mkReg(fill);
endmodule

interface PartialWordInit;
  method Bit#(95) value;
endinterface

// Bluesim builds the initial value of r with a concatenation in an
// expression context. Bluesim constructs instances in name order, so
// allOnes is constructed just before r and that concatenation gets the
// freed storage.
(* synthesize *)
module mkPartialWordInit#(parameter Bit#(31) hi, parameter Bit#(64) lo)(PartialWordInit);
  Empty allOnes <- mkAllOnes('1);
  Reg#(Bit#(95)) r <- mkReg({hi, lo});
  method value = r;
endmodule

(* synthesize *)
module sysWideDataMask();
  PartialWord dut <- mkPartialWord;
  PartialWordInit fromParams <- mkPartialWordInit(31'h5abcdef0, 64'hfedcba9876543210);

  rule check;
    let value = dut.combine(31'h5abcdef0, 64'hfedcba9876543210);
    $display("%h", value);
    $display("%h", dut.readHigh(value));
    $display("%h", dut.readAcrossWords(value));
    $display("%h", fromParams.value);
    $display("%b", fromParams.value == value);
    $finish(0);
  endrule
endmodule

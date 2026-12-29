typedef struct {
   Bit#(w) payload;
   Bool    valid;
} Packet#(numeric type w) deriving (Bits, Eq);

interface BasicOpsIfc#(numeric type w);
   method Bit#(w) pass(Bit#(w) x);
   method Bit#(w) bitOps(Bit#(w) a, Bit#(w) b);
   method Bit#(w) addSub(Bit#(w) a, Bit#(w) b);
   method Bit#(w) litArith(Bit#(w) a);
   method Bit#(w) shiftLeft(Bit#(w) a, Bit#(4) sh);
   method Bit#(w) shiftRight(Bit#(w) a, Bit#(4) sh);
   method Int#(w) shiftRightArith(Int#(w) a, Bit#(4) sh);
   method Bit#(1) getMsb(Bit#(w) a);
   method Bit#(1) getLsb(Bit#(w) a);
   method Bool    ult(UInt#(w) a, UInt#(w) b);
   method Bool    ule(UInt#(w) a, UInt#(w) b);
   method Bool    slt(Int#(w) a, Int#(w) b);
   method Bool    sle(Int#(w) a, Int#(w) b);
   method Bit#(TAdd#(w, 4)) zext(Bit#(w) a);
   method Int#(TAdd#(w, 4)) sext(Int#(w) a);
   method Bit#(w) trunc(Bit#(TAdd#(w, 4)) a);
   method Bit#(TMul#(2, w)) dup(Bit#(w) a);
   method Bit#(w) widthAsW();
   method Bit#(32) widthAs32();
   method Maybe#(Bit#(w)) wrapMaybe(Bool v, Bit#(w) a);
   method Tuple2#(Bit#(w), Bool) wrapTuple(Bit#(w) a, Bool v);
   method Packet#(w) wrapPacket(Bit#(w) a, Bool v);
endinterface

(* synthesize *)
module mkBasicOps (BasicOpsIfc#(w));
   method Bit#(w) pass(Bit#(w) x) = x;
   method Bit#(w) bitOps(Bit#(w) a, Bit#(w) b) = ((a & b) | (a ^ ~b));
   method Bit#(w) addSub(Bit#(w) a, Bit#(w) b) = (a + b) - 1;
   method Bit#(w) litArith(Bit#(w) a) = (a + 10) - 3;
   method Bit#(w) shiftLeft(Bit#(w) a, Bit#(4) sh) = a << sh;
   method Bit#(w) shiftRight(Bit#(w) a, Bit#(4) sh) = a >> sh;
   method Int#(w) shiftRightArith(Int#(w) a, Bit#(4) sh) = a >> sh;
   method Bit#(1) getMsb(Bit#(w) a) = msb(a);
   method Bit#(1) getLsb(Bit#(w) a) = lsb(a);
   method Bool    ult(UInt#(w) a, UInt#(w) b) = a < b;
   method Bool    ule(UInt#(w) a, UInt#(w) b) = a <= b;
   method Bool    slt(Int#(w) a, Int#(w) b) = a < b;
   method Bool    sle(Int#(w) a, Int#(w) b) = a <= b;
   method Bit#(TAdd#(w, 4)) zext(Bit#(w) a) = zeroExtend(a);
   method Int#(TAdd#(w, 4)) sext(Int#(w) a) = signExtend(a);
   method Bit#(w) trunc(Bit#(TAdd#(w, 4)) a) = truncate(a);
   method Bit#(TMul#(2, w)) dup(Bit#(w) a) = {a, a};
   method Bit#(w) widthAsW() = fromInteger(valueOf(w));
   method Bit#(32) widthAs32() = fromInteger(valueOf(w));
   method Maybe#(Bit#(w)) wrapMaybe(Bool v, Bit#(w) a) = v ? tagged Valid a : tagged Invalid;
   method Tuple2#(Bit#(w), Bool) wrapTuple(Bit#(w) a, Bool v) = tuple2(a, v);
   method Packet#(w) wrapPacket(Bit#(w) a, Bool v) = Packet { payload: a, valid: v };
endmodule

(* synthesize *)
module sysBasicOpsBSV ();
   BasicOpsIfc#(1)   u1   <- mkBasicOps;
   BasicOpsIfc#(2)   u2   <- mkBasicOps;
   BasicOpsIfc#(8)   u8   <- mkBasicOps;
   BasicOpsIfc#(16)  u16  <- mkBasicOps;
   BasicOpsIfc#(64)  u64  <- mkBasicOps;
   BasicOpsIfc#(128) u128 <- mkBasicOps;

   Reg#(Bit#(2)) step <- mkReg(0);
   Reg#(Bool)    ok   <- mkReg(True);

   rule step0 (step == 0);
      Bool pass = True;

      // w = 1 corner cases (signed -1 < 0, literal truncation 10 mod 2 = 0, etc.)
      if (u1.pass(1'b1) != 1'b1) pass = False;
      if (u1.bitOps(1'b1, 1'b0) != 1'b0) pass = False;
      if (u1.addSub(1'b1, 1'b1) != 1'b1) pass = False;
      if (u1.litArith(1'b0) != 1'b1) pass = False; // (0 + 0) - 1 = 1 mod 2
      if (u1.shiftLeft(1'b1, 0) != 1'b1) pass = False;
      if (u1.shiftRight(1'b1, 0) != 1'b1) pass = False;
      if (u1.shiftRightArith(-1, 1) != -1) pass = False;
      if (u1.getMsb(1'b1) != 1'b1 || u1.getLsb(1'b1) != 1'b1) pass = False;
      if (!u1.ult(0, 1)) pass = False;
      if (!u1.slt(-1, 0)) pass = False;
      if (!u1.sle(-1, -1)) pass = False;
      if (u1.zext(1'b1) != 5'b00001) pass = False;
      if (u1.sext(-1) != -1) pass = False;
      if (u1.trunc(5'b10101) != 1'b1) pass = False;
      if (u1.dup(1'b1) != 2'b11) pass = False;
      if (u1.widthAsW() != 1'b1 || u1.widthAs32() != 32'd1) pass = False;
      if (u1.wrapMaybe(True, 1'b1) != tagged Valid 1'b1) pass = False;
      if (u1.wrapTuple(1'b1, True) != tuple2(1'b1, True)) pass = False;
      if (u1.wrapPacket(1'b1, True) != Packet { payload: 1'b1, valid: True }) pass = False;

      // w = 2 (literal 10 mod 4 = 2, -3 mod 4 = 1)
      if (u2.litArith(2'd1) != 2'd0) pass = False; // (1 + 2 - 3) mod 4 = 0
      if (!u2.slt(-2, 1)) pass = False;
      if (u2.widthAsW() != 2'd2 || u2.widthAs32() != 32'd2) pass = False;

      // w = 8
      if (u8.pass(8'hA5) != 8'hA5) pass = False;
      if (u8.bitOps(8'hF0, 8'hAA) != 8'hA5) pass = False;
      if (u8.addSub(8'd10, 8'd20) != 8'd29) pass = False;
      if (u8.litArith(8'd5) != 8'd12) pass = False;
      if (u8.shiftLeft(8'h03, 2) != 8'h0C) pass = False;
      if (u8.shiftRight(8'hC0, 2) != 8'h30) pass = False;
      if (u8.shiftRightArith(-16, 2) != -4) pass = False;
      if (u8.getMsb(8'h80) != 1'b1 || u8.getLsb(8'h80) != 1'b0) pass = False;
      if (!u8.ult(10, 200)) pass = False;
      if (!u8.ule(10, 10)) pass = False;
      if (!u8.slt(-10, 5)) pass = False;
      if (!u8.sle(-10, -10)) pass = False;
      if (u8.zext(8'hAB) != 12'h0AB) pass = False;
      if (u8.sext(-5) != -5) pass = False;
      if (u8.trunc(12'hF34) != 8'h34) pass = False;
      if (u8.dup(8'h5A) != 16'h5A5A) pass = False;
      if (u8.widthAsW() != 8'd8 || u8.widthAs32() != 32'd8) pass = False;
      if (u8.wrapMaybe(False, 8'hFF) != tagged Invalid) pass = False;
      if (u8.wrapPacket(8'h7E, True) != Packet { payload: 8'h7E, valid: True }) pass = False;

      // w = 16
      if (u16.addSub(16'h1000, 16'h0005) != 16'h1004) pass = False;
      if (!u16.slt(-30000, 30000)) pass = False;
      if (u16.dup(16'hBEEF) != 32'hBEEFBEEF) pass = False;

      // w = 64
      if (u64.addSub(64'h00000001_00000000, 64'd2) != 64'h00000001_00000001) pass = False;
      if (!u64.slt(-1, 0)) pass = False;
      if (u64.widthAsW() != 64'd64 || u64.widthAs32() != 32'd64) pass = False;

      // w = 128
      Bit#(128) bigA = {64'h80000000_00000000, 64'h00000000_00000001};
      Bit#(128) bigB = {64'h00000000_00000000, 64'h00000000_00000005};
      if (u128.addSub(bigA, bigB) != {64'h80000000_00000000, 64'h00000000_00000005}) pass = False;
      if (!u128.slt(unpack(bigA), unpack(bigB))) pass = False;
      if (u128.getMsb(bigA) != 1'b1 || u128.getLsb(bigA) != 1'b1) pass = False;
      if (u128.widthAsW() != 128'd128 || u128.widthAs32() != 32'd128) pass = False;

      ok <= ok && pass;
      step <= 1;
   endrule

   rule step1 (step == 1);
      Bool pass = True;
      if (u1.shiftLeft(1'b1, 1) != 1'b0) pass = False;
      if (u1.shiftRight(1'b1, 1) != 1'b0) pass = False;
      if (u1.ult(1, 0) || u1.slt(0, -1) || u1.sle(0, -1)) pass = False;
      if (u2.slt(1, -2)) pass = False;
      if (u8.ult(200, 10) || u8.ule(11, 10) || u8.slt(5, -10) || u8.sle(5, -10)) pass = False;
      if (u8.wrapMaybe(True, 8'h42) != tagged Valid 8'h42) pass = False;
      if (u16.slt(30000, -30000)) pass = False;
      if (u64.slt(0, -1)) pass = False;
      Bit#(128) bigA = {64'h80000000_00000000, 64'h00000000_00000001};
      Bit#(128) bigB = {64'h00000000_00000000, 64'h00000000_00000005};
      if (u128.slt(unpack(bigB), unpack(bigA))) pass = False;

      $display("BasicOpsBSV: %s", (ok && pass) ? "PASS" : "FAIL");
      step <= 2;
   endrule

   rule finish (step == 2);
      $finish(0);
   endrule
endmodule

package StateLoop;

// Each function returns the lowest set bit of its input.  Every step of the
// loop asks whether the state is still the initial one, and the state is a
// conditional value that shares the states of all earlier steps.  The test
// is written in the "if" itself: as a function argument, the evaluator
// shares its result, and the one-bit loops are no test of ITransform.

typedef enum { Idle, Busy, Done } Phase deriving (Eq, Bits);

// The test of a one-bit state is its negation
function Bit#(n) bitEq(Bit#(n) bs);
   Bit#(n) res = 0;
   Bit#(1) state = 0;
   for (Integer i = 0; i < valueOf(n); i = i + 1)
      if (state == 0) begin
         if (bs[i] == 1) begin
            res[i] = 1;
            state = 1;
         end
      end
   return res;
endfunction

function Bit#(n) bitLess(Bit#(n) bs);
   Bit#(n) res = 0;
   Bit#(1) state = 0;
   for (Integer i = 0; i < valueOf(n); i = i + 1)
      if (state < 1) begin
         if (bs[i] == 1) begin
            res[i] = 1;
            state = 1;
         end
      end
   return res;
endfunction

function Bit#(n) bitSigned(Bit#(n) bs);
   Bit#(n) res = 0;
   Int#(1) state = 0;
   for (Integer i = 0; i < valueOf(n); i = i + 1)
      if (0 <= state) begin
         if (bs[i] == 1) begin
            res[i] = 1;
            state = -1;
         end
      end
   return res;
endfunction

// The test of a wider state is a comparison with a constant
function Bit#(n) wideEq(Bit#(n) bs);
   Bit#(n) res = 0;
   Bit#(4) state = 3;
   for (Integer i = 0; i < valueOf(n); i = i + 1)
      if (state == 3) begin
         if (bs[i] == 1) begin
            res[i] = 1;
            state = 12;
         end
      end
   return res;
endfunction

function Bit#(n) wideLess(Bit#(n) bs);
   Bit#(n) res = 0;
   UInt#(4) state = 3;
   for (Integer i = 0; i < valueOf(n); i = i + 1)
      if (state < 7) begin
         if (bs[i] == 1) begin
            res[i] = 1;
            state = 12;
         end
      end
   return res;
endfunction

function Bit#(n) wideSigned(Bit#(n) bs);
   Bit#(n) res = 0;
   Int#(4) state = -5;
   for (Integer i = 0; i < valueOf(n); i = i + 1)
      if (state <= -2) begin
         if (bs[i] == 1) begin
            res[i] = 1;
            state = 6;
         end
      end
   return res;
endfunction

function Bit#(n) enumEq(Bit#(n) bs);
   Bit#(n) res = 0;
   Phase state = Idle;
   for (Integer i = 0; i < valueOf(n); i = i + 1)
      if (state == Idle) begin
         if (bs[i] == 1) begin
            res[i] = 1;
            state = Done;
         end
      end
   return res;
endfunction

function Bit#(n) wideLessEqual(Bit#(n) bs);
   Bit#(n) res = 0;
   UInt#(4) state = 3;
   for (Integer i = 0; i < valueOf(n); i = i + 1)
      if (state <= 7) begin
         if (bs[i] == 1) begin
            res[i] = 1;
            state = 12;
         end
      end
   return res;
endfunction

function Bit#(n) wideSignedLess(Bit#(n) bs);
   Bit#(n) res = 0;
   Int#(4) state = -5;
   for (Integer i = 0; i < valueOf(n); i = i + 1)
      if (state < -2) begin
         if (bs[i] == 1) begin
            res[i] = 1;
            state = 6;
         end
      end
   return res;
endfunction

endpackage

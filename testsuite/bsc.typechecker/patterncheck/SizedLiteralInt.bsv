// A sized literal at Int#(n) gives the bits of the value: 8'hFF is -1.

// the second arm can never match
function Bool dupNegative(Int#(8) x);
   return (case (x) matches
              8'hFF: True;
              8'hFF: False;
              default: False;
           endcase);
endfunction

// all four bit patterns of Int#(2) are matched
function Bool allBits(Int#(2) x);
   return (case (x) matches
              2'b00: True;
              2'b01: False;
              2'b10: True;
              2'b11: False;
           endcase);
endfunction

// 2'b11, which is -1, is not matched
function Bool missingNegative(Int#(2) x);
   return (case (x) matches
              2'b00: True;
              2'b01: False;
              2'b10: True;
           endcase);
endfunction

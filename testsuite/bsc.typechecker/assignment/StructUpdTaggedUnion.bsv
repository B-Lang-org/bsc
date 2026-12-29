typedef union tagged {
   struct { Bool a; Bit#(8) b; } Foo;
   void Bar;
} U;

function Bool f(U u);
   case (u) matches
      tagged Foo .s: begin
         let t = s;
         t.a = True;
         return t.a;
      end
      default: return False;
   endcase
endfunction

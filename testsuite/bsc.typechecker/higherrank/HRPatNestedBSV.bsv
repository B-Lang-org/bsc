typedef struct {
   Maybe#(a) val provisos (Literal#(a), Eq#(a));
} BoxLit;

function Bool isZero(BoxLit b);
   case (b) matches
      BoxLit { val: tagged Valid 0 }: return True;
      default: return False;
   endcase
endfunction

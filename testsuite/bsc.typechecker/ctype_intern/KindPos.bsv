package KindPos;

function Bool f1(Prelude::Maybe#(Prelude::Bool) x) = True;

// the next declaration has one type argument too many
function Bool f2(Prelude::Maybe#(Prelude::Bool, Prelude::Bool) y) = True;

endpackage

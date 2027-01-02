package TopOk;

import DepBad::*;

// a valid use of the qualified type
function Bool topOk(Prelude::Maybe#(Prelude::Bool) x) = isValid(x);

endpackage

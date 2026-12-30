package FrontEndIncB;

// Imports a package whose definitions lie in an include file (see
// frontend.exp)

import FrontEndIncA::*;

function Bool flagOf(IncT t) = t.flag;

endpackage

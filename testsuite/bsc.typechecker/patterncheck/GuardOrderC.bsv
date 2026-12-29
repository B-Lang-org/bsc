package GuardOrderC;

import GuardOrderB::*;
import GuardOrderA::*;

function Bool useBoth(Bool x) = orderB(x) && (guarded(P, x, x, x) == 1);

endpackage

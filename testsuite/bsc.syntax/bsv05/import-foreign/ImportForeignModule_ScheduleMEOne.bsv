// The ME scheduling annotation is not supported, also for one method

interface Ifc;
   method Action c;
endinterface

import "BVI" VMod =
module mkMod (Ifc);
   method c() enable(EN_C);
   schedule ME (c);
   schedule c C c;
endmodule

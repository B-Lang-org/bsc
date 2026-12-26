interface IfcA;
   method Action a1();
   method Action a2();
   method Action a3();
endinterface

interface IfcB;
   method Action b1();
   method Action b2();
endinterface

// Two fields are missing
import "BVI" VModA =
  module mkA (IfcA);
     default_clock clk();
     default_reset rst();
     method a2() enable(EN_a2);
     schedule a2 C a2;
  endmodule

// One field is missing
import "BVI" VModB =
  module mkB (IfcB);
     default_clock clk();
     default_reset rst();
     method b1() enable(EN_b1);
     schedule b1 C b1;
  endmodule

// One field is not in the interface
import "BVI" VModC =
  module mkC (IfcB);
     default_clock clk();
     default_reset rst();
     method b1() enable(EN_b1);
     method b2() enable(EN_b2);
     method b3() enable(EN_b3);
     schedule (b1, b2, b3) C (b1, b2, b3);
  endmodule

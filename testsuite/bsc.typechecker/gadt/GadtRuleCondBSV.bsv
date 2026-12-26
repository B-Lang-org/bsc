import GadtConBuild::*;

// Refining constructor pattern in a BSV rule guard reports T0178
module sysGadtRuleCondBSV();
    rule r (eBool matches tagged LitBool .b &&& b);
        $finish(0);
    endrule
endmodule

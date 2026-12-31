import GadtConBuild::*;

// Internal evidence fields (_ev1) must stay hidden from user struct syntax.
Expr#(Bool) bad = tagged LitBool { _ev1: ?, _1: True };

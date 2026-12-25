package Bo2BloogleBsv;

// Type variables named "data" and "in" are common in BSV, and Haskell
// reserves both words.
interface Holder#(type data);
   method data held();
   method Action hold(data value);
endinterface

interface Stage#(type in, type out);
   method out apply(in value);
endinterface

typedef struct {
   data payload;
   Bool last;
} Packet#(type data);

// GHC reserves "role" in types only.
typedef struct {
   role who;
} Part#(type role);

endpackage

package RelP;

typedef Bit#(16) Inner;
typedef Inner Outer;
typedef Maybe#(Outer) MOuter;
typedef struct { Outer f; Bool g; } SR deriving (Bits, Eq);

function Outer idOuter(Outer x) = x;

endpackage

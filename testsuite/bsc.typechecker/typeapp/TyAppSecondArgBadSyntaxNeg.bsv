function Tuple2#(a, b) mkPair(a x, b y) = tuple2(x, y);

function Tuple2#(Bool, Bool) bad(Bool x) = mkPair#(type Bool, type +)(x, x);

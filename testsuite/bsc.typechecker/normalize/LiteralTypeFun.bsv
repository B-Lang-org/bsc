package LiteralTypeFun;

// A literal application of a numeric type function in a written type
// is shown as its value in a message.

function Bool addWidth(Bit#(TAdd#(1,2)) x) = x;

function Bool logWidth(Bit#(TLog#(256)) x) = x;

endpackage

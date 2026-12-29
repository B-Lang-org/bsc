package GenericHRReduceBSV;

// The proviso of the field makes its own variable equal to the parameter
// of the struct.
typedef struct {
    function Bit#(m) widen(Bit#(n) x) provisos (Add#(n, 0, m));
    Bit#(n) val;
} WidenS#(numeric type n);

endpackage

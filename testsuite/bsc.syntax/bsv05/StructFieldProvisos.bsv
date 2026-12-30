typedef struct { t val; } MyModule#(type t);

typedef struct {
   function Bit#(sa) convert(a x) provisos (Bits#(a, sa));
   function Bit#(sb) altFn(b y) convertAlt provisos (Bits#(b, sb));
   function (function Bool g(Bool b)) nested(Bool a);
   function (function Bool g(Bool b)) getFn();
   function MyModule#(Bool) modField(Bool x);
} StructFieldProvisos;

function Bool useNested(StructFieldProvisos s);
   return s.nested(True)(False) && s.getFn(True) && s.modField(True).val;
endfunction

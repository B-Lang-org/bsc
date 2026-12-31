package OrphanAnnotations;

// The annotations of a typeclass and of an instance have to be printed in
// a form that the parser accepts

typeclass orphan POrphan#(type a);
   function Bool pOrphan(a x);
endtypeclass

typedef enum { Local } Local;

instance orphan POrphan#(Local);
   function pOrphan(x) = True;
endinstance

endpackage

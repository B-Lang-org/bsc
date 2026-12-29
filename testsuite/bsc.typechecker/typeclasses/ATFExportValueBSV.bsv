package ATFExportValueBSV;

export Container;
export unbox;

typeclass Container#(type f, type e)
  dependencies (f determines e);
    type Elem#(type f) = e;
    function e extract(f container);
endtypeclass

function Elem#(f) unbox(f x) provisos (Container#(f, e));
    return extract(x);
endfunction

endpackage

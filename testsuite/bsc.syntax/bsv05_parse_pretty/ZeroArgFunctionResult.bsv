// A method or function prototype without arguments whose result is a function

interface IfcFn;
   method (function Bool g(Bool b)) getFn();
endinterface

typeclass HasFn#(type t);
   function (function Bool g(t b)) getFnC();
endtypeclass

function Bool useFn(IfcFn i);
   return i.getFn(True);
endfunction

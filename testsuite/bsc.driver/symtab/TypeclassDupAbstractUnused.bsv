import TypeclassDupSuperAbstract_Wrapper::*;
import TypeclassDupSuperAbstract_Leaf::*;

// Only the name of the typeclass is used
function Bool fn(x v) provisos (C#(x));
  return True;
endfunction

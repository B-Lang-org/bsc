import TypeclassDupSuperAbstract_Leaf::*;
import TypeclassDupSuperAbstract_Wrapper::*;

// Only the name of the typeclass is used
function Bool fn(x v) provisos (C#(x));
  return True;
endfunction

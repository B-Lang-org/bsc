import TypeclassDupSuperAbstract_Leaf::*;
import TypeclassDupAbstractQual_User::*;

// The typeclass is named with its defining package, which is imported
// here.  The abstract re-export is only loaded as a dependency of the
// other import.
function Bool fn(x v) provisos (TypeclassDupSuperAbstract_Leaf::C#(x));
  return userFn(v);
endfunction

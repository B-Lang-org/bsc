import TypeclassDupSuperAbstract_Wrapper::*;

// Only the abstract re-export of the typeclass is imported
function Bool fn(x v) provisos (C#(x));
  return True;
endfunction

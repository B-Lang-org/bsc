typedef struct {
   function a fld(b x);
} Q#(type a);

function _lsp0 useMatch(Q#(_lsp0) q);
   match Q { fld: .g } = q;
   return g(True);
endfunction

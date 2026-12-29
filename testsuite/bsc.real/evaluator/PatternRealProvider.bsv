package PatternRealProvider;

// A default method with real literal patterns.  A default is kept in the
// .bo as it was parsed, so the patterns are written there.
typeclass Arm#(type a);
   function Integer arm(a tag, Real x);
      case (x) matches
         -1.5: return 0;
         2.5e-1: return 1;
         default: return 2;
      endcase
   endfunction
endtypeclass

endpackage

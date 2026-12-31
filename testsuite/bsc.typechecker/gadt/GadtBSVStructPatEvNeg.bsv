import ExistPermuteProvisos::*;

// Naming hidden _ev1 in BSV pattern must fail with T0016 (ENotField)
function Bool badPat(PackPair p);
    case (p) matches
        tagged PackIt { _ev1: .d, _1: .x, _2: .y }: return True;
    endcase
endfunction

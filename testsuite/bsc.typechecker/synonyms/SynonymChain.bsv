package SynonymChain;

// Each synonym mentions the one before it twice, so S64 names a type
// with 2^64 leaves.
typedef Bit#(1) S0;
typedef Tuple2#(S0, S0) S1;
typedef Tuple2#(S1, S1) S2;
typedef Tuple2#(S2, S2) S3;
typedef Tuple2#(S3, S3) S4;
typedef Tuple2#(S4, S4) S5;
typedef Tuple2#(S5, S5) S6;
typedef Tuple2#(S6, S6) S7;
typedef Tuple2#(S7, S7) S8;
typedef Tuple2#(S8, S8) S9;
typedef Tuple2#(S9, S9) S10;
typedef Tuple2#(S10, S10) S11;
typedef Tuple2#(S11, S11) S12;
typedef Tuple2#(S12, S12) S13;
typedef Tuple2#(S13, S13) S14;
typedef Tuple2#(S14, S14) S15;
typedef Tuple2#(S15, S15) S16;
typedef Tuple2#(S16, S16) S17;
typedef Tuple2#(S17, S17) S18;
typedef Tuple2#(S18, S18) S19;
typedef Tuple2#(S19, S19) S20;
typedef Tuple2#(S20, S20) S21;
typedef Tuple2#(S21, S21) S22;
typedef Tuple2#(S22, S22) S23;
typedef Tuple2#(S23, S23) S24;
typedef Tuple2#(S24, S24) S25;
typedef Tuple2#(S25, S25) S26;
typedef Tuple2#(S26, S26) S27;
typedef Tuple2#(S27, S27) S28;
typedef Tuple2#(S28, S28) S29;
typedef Tuple2#(S29, S29) S30;
typedef Tuple2#(S30, S30) S31;
typedef Tuple2#(S31, S31) S32;
typedef Tuple2#(S32, S32) S33;
typedef Tuple2#(S33, S33) S34;
typedef Tuple2#(S34, S34) S35;
typedef Tuple2#(S35, S35) S36;
typedef Tuple2#(S36, S36) S37;
typedef Tuple2#(S37, S37) S38;
typedef Tuple2#(S38, S38) S39;
typedef Tuple2#(S39, S39) S40;
typedef Tuple2#(S40, S40) S41;
typedef Tuple2#(S41, S41) S42;
typedef Tuple2#(S42, S42) S43;
typedef Tuple2#(S43, S43) S44;
typedef Tuple2#(S44, S44) S45;
typedef Tuple2#(S45, S45) S46;
typedef Tuple2#(S46, S46) S47;
typedef Tuple2#(S47, S47) S48;
typedef Tuple2#(S48, S48) S49;
typedef Tuple2#(S49, S49) S50;
typedef Tuple2#(S50, S50) S51;
typedef Tuple2#(S51, S51) S52;
typedef Tuple2#(S52, S52) S53;
typedef Tuple2#(S53, S53) S54;
typedef Tuple2#(S54, S54) S55;
typedef Tuple2#(S55, S55) S56;
typedef Tuple2#(S56, S56) S57;
typedef Tuple2#(S57, S57) S58;
typedef Tuple2#(S58, S58) S59;
typedef Tuple2#(S59, S59) S60;
typedef Tuple2#(S60, S60) S61;
typedef Tuple2#(S61, S61) S62;
typedef Tuple2#(S62, S62) S63;
typedef Tuple2#(S63, S63) S64;

function Bool isSet(S64 x);
   return True;
endfunction

endpackage

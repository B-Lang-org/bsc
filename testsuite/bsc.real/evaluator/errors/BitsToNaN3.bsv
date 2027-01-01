(* synthesize *)
module sysBitsToNaN3();

    // NaN (if e = 2047 and f !=0)
    // Test a quiet NaN (the top mantissa bit is set)
    Bit#(1) sign1 = 0;
    Bit#(52) mantissa1 = 1 << 51;
    Bit#(11) exp1 = 2047;
    Real r1 = $bitstoreal({sign1, exp1, mantissa1});

    function m(s) = $display(message(s,s));

    rule r;
      m("r1 = " + realToString(r1));
    endrule
endmodule

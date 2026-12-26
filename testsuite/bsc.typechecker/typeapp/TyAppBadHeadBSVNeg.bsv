function (function Bool fn(Bool x)) getFn(Bool sel);
    function Bool idB(Bool x) = sel ? x : !x;
    return idB;
endfunction

// Applying #(type ...) to a general call result fails with T0180.
function Bool bad();
    return (getFn(True))#(type Bool)(False);
endfunction

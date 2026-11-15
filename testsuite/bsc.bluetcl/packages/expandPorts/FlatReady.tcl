package require portUtil

# Some interfaces expose the ready pin as a separate method.
set flat {
    {method ready ready {args {}} {results {}}}
    {method RDY_ready RDY_ready {args {}} {results {{{port done} {size 1}}}}}
}
puts [portUtil::fixPorts $flat]

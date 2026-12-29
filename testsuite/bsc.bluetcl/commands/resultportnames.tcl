namespace import ::Bluetcl::*
# A Bluesim .ba has no emitted-name cache: the query joins the observations
# to the interface ports itself.
flags set {-sim}
bpackage load ResultPortNames
module load mkResultPortNames
set candidates [dict create]
foreach row [module wiretypecandidates mkResultPortNames] {
    lassign $row wire types
    set nominals {}
    foreach ty $types {
        set ty [string map {:: .} $ty]
        if {[string match ResultPortNames.* $ty]} { lappend nominals $ty }
    }
    dict set candidates $wire [lsort $nominals]
}
foreach {wire wanted} {
    second ResultPortNames.Nibbles
    third ResultPortNames.TaggedPayload
} {
    if {![dict exists $candidates $wire]} { error "lost $wire" }
    if {[dict get $candidates $wire] ne $wanted} {
        error "$wire: expected $wanted, got [dict get $candidates $wire]"
    }
}
puts "PASS: a result port named like another method keeps the type of its own method"

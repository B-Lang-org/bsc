namespace import ::Bluetcl::*

# Show how the synonyms of package RelP expand.
proc show {tag} {
    foreach t {RelP::Inner RelP::Outer RelP::MOuter RelP::SR} {
        puts "$tag | $t | [type full $t]"
    }
    puts "$tag | bitify | [type bitify RelP::Outer]"
}

# Version 1 of the package, then version 2 after "bpackage clear".
flags set -p relv1:%/Libraries
bpackage load RelP
show first
bpackage clear
flags set -p relv2:%/Libraries
bpackage load RelP
show second

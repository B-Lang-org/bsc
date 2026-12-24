#!/usr/bin/perl
# Filter the test list (one .exp path per line, as produced by
# sort-by-time.pl) down to the directories named in $TESTDIRS, a
# space-separated list of directory prefixes relative to the testsuite
# root (e.g. "bsc.mcd bsc.lib/BRAM").  Matching is directory-boundary
# aware: "bsc.lib" matches bsc.lib/... but not bsc.libextra/...  A
# leading "./" and trailing slashes of a prefix are ignored.
#
# A pass-through no-op when TESTDIRS is unset or empty, so local runs
# are unaffected.  Used by CI to shard the testsuite across parallel
# jobs.  A prefix that selects no test is an error, so that a misspelled
# prefix cannot shrink a run without notice: it is reported, the exit
# status is 1 and the only line printed is one that is no test path.
# The exit status of a filter is lost in the pipeline of run-tests-setup;
# double-directory.pl, the last user of the list, dies on that line.
use strict;
use warnings;

my $dirs = $ENV{TESTDIRS};
if (!defined($dirs) || $dirs =~ /^\s*$/) {
    print while (<STDIN>);
    exit 0;
}

my @prefixes;
foreach my $p (split(' ', $dirs)) {
    $p =~ s{^(?:\./+)+}{};
    $p =~ s{/+$}{};
    push @prefixes, $p if length $p;
}

my %hits = map { $_ => 0 } @prefixes;
my @selected;
while (my $line = <STDIN>) {
    my $path = $line;
    $path =~ s/^\s+//;
    $path =~ s/\s+$//;
    $path =~ s{^\./}{};
    my $keep = 0;
    foreach my $p (@prefixes) {
        if ($path eq $p || index($path, "$p/") == 0) {
            $hits{$p}++;
            $keep = 1;
        }
    }
    push @selected, $line if $keep;
}

my @unmatched = grep { $hits{$_} == 0 } @prefixes;
if (@unmatched || !@prefixes) {
    print STDERR "ERROR: TESTDIRS: no test under `$_'\n" foreach @unmatched;
    print STDERR "ERROR: TESTDIRS=`$dirs' names a directory without tests: no test selected\n";
    print "TESTDIRS-selects-no-test\n";
    exit 1;
}
print @selected;

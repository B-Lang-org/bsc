#! perl -w
use strict;
use Cwd qw(abs_path getcwd);
use File::Basename qw(dirname);
use File::Spec;
use FindBin;
use POSIX qw(isfinite);

# The timing file uses paths relative to the suite root, even when
# run-tests-setup is invoked in a test subdirectory.
my $root = abs_path("$FindBin::Bin/..");
my $subdir = File::Spec->abs2rel(getcwd(), $root);
my $tool = shift // "";
$tool =~ s{^\./+}{};
$tool =~ s{/+$}{};
$tool = "bsc" unless length $tool;

open my $find, "-|", "find", ".", "-name", "*.exp" or die "find: $!";
my @tests;
while (<$find>) {
    if ($subdir eq ".") {
        next if m{^\./(?:site\.exp$|config/|lib/)};
        next unless m{^\./\Q$tool\E[/.]};
    } elsif ($tool ne "bsc") {
        next unless m{^\./\Q$tool\E[/.]};
    }
    push @tests, $_;
}
close $find or die "Test discovery failed (find status $?)\n";

my %time;
my $history = "$root/timing.txt";
if ($ENV{RUN_TESTCASES_IN_ORDER_OF_TIME} && open(my $fh, "<", $history)) {
    while (<$fh>) {
        if (/^\s*(\d+(?:\.\d+)?)\s+(\S+)\s*$/ && isfinite($1)) {
            $time{$2} = $1;
        } else {
            chomp;
            warn "Ignoring malformed line in $history: $_\n";
        }
    }
}

if (%time) {
    my @times = sort { $a <=> $b } values %time;
    my $median = $times[int(@times / 2)];
    my %cost;
    for my $test (@tests) {
        my $dir = File::Spec->catdir($subdir, dirname($test));
        $cost{$test} = $time{$dir} // $median;
    }
    @tests = sort { $cost{$b} <=> $cost{$a} } @tests;
    my $skip = $ENV{SKIP_SLOWEST_TESTCASES} || 0;
    die "Invalid SKIP_SLOWEST_TESTCASES\n" unless $skip =~ /^\d+$/;
    warn "skipping slow testcase: $_" for splice @tests, 0, $skip;
}

die "No tests found for tool '$tool' in " . getcwd() . "\n" unless @tests;
print @tests;

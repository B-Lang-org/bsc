#! perl -nlw
# Ignore diagnostics and aggregate records without a test directory.
my $seconds = qr/\d+(?:\.\d+)?/;
next unless /^check_[^,]+, ($seconds), ($seconds), ($seconds), (.+)$/;
my ($user, $dir) = ($2, $4);
next unless $dir =~ s{^.*testsuite/}{} && length $dir;
$cpu{$dir} += $user;
END {
  for (sort { $cpu{$b} <=> $cpu{$a} } keys %cpu) {
    printf "%8.1f %s\n", $cpu{$_}, $_;
  }
}

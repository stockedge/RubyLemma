use strict;
use warnings;
use utf8;
use integer;
use Config;
use JSON::PP;
die unless $Config{ivsize} == 8;
my ($a, $b, $zero, $max) = (-3, 2, 0, 9223372036854775807);
my $division = eval { 1 / $zero };
die unless $@ =~ /division by zero/;
my $reads = 0;
sub touch { ++$reads; return 1 }
my $short = $zero && touch();
my $pair = [$short ? JSON::PP::true : JSON::PP::false, $reads];
die unless ($b && touch()) && $reads == 1;
print JSON::PP->new->canonical->utf8->encode({
  neg_lhs => $a / $b, neg_rhs => (-$a) / (-$b),
  zero => "div_by_zero", max_plus_one => $max + 1,
  null => undef, short_circuit => $pair, unicode => "猫🙂"
});

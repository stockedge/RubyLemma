use v5.40;
use strict;
use warnings;

sub validate {
    my ($raw, $target) = @_;
    my $many = wantarray;
    die "void\n" unless defined $many;
    return $many ? () : undef unless defined $raw;
    my $text = $raw eq "$target" ? 1 : 0;
    my $number = $raw == $target ? 1 : 0;
    my $truth = $raw ? 1 : 0;
    my $valid = $number && $text && $target >= 0 ? 1 : 0;
    return $many ? ($valid, $text, $number, $truth) : $valid;
}
1;

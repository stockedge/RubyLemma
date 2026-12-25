use v5.40;
use strict;
use warnings;
use JSON::PP;
use Config;
use B ();

die "unsupported Perl" unless $^V eq v5.40.1 && $Config{ivsize} == 8;
my ($mode, $path) = @ARGV;
my $source = do { local $/; open my $fh, '<', $path or die $!; <$fh> };
if ($mode eq 'tree') {
    require PPI;
    die "PPI version" unless PPI->VERSION eq '1.284';
    my $doc = PPI::Document->new(\$source) or die "PPI";
    die "invalid tree" unless $doc->complete && $doc->serialize eq $source;
    my @nodes;
    for my $t ($doc->tokens) {
        next unless $t->significant;
        push @nodes, { type => ref($t), text => $t->content, span => [@{$t->location}[0,1]] };
    }
    print JSON::PP->new->canonical->encode(\@nodes);
    exit;
}
require $path;
if ($mode eq 'ops') {
    my @ops;
    my $op = B::svref_2object(\&validate)->START;
    my %seen;
    while ($$op && !$seen{$$op}++) {
        push @ops, [$op->name, $op->flags & 3];
        $op = $op->next;
    }
    print encode_json(\@ops);
    exit;
}
my $rows = decode_json(do { local $/; <STDIN> });
for my $row (@$rows) {
    my ($raw, $target) = @$row;
    if ($mode eq 'guard') {
        die "accepted invalid input" if valid_wire($raw, $target);
        say "guard";
        next;
    }
    die "invalid wire" if $mode eq 'reverse' && !valid_wire($raw, $target);
    my @warnings;
    local $SIG{__WARN__} = sub {
        my ($msg) = @_;
        die $msg unless $msg =~ /isn't numeric in numeric eq/;
        push @warnings, 'numeric';
    };
    my $value = scalar validate($raw, $target);
    my $first = scalar @warnings;
    my @values = validate($raw, $target);
    my $second = scalar(@warnings) - $first;
    my $void = eval { validate($raw, $target); 1 };
    die "unexpected void result" if $void || $@ ne "void\n";
    say join('|', $value // '_', scalar(@values), join(',', @values), $first, $second, 'void');
}

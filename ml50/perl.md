# Perl validation profile (#127)

Run `lake build ML50` followed by `ruby tools/ml50_perl.rb` from a clean checkout.
The reference environment uses Ubuntu 26.04 x86-64, Perl 5.40.1 with
64-bit integers and PPI 1.284. Use the Docker build from ml50-profiles.yml
with ML50_PERL_DOCKER=1, or set ML50_PERL_PACKAGES to the Linux directory
of the nine deb files listed in adapters/ml50/perl/packages.sha256.
The latter path checks hashes before extraction into a temporary directory.
On Windows provide the path visible inside WSL.

The admitted program is test/fixtures/ml50/perl127/validate.pl.
PPI records significant tokens with one-based positions. The B inspection
checks selected operations along the execution chain. This is a check on
a pinned function, not a complete control-flow analysis. Source changes
outside the admitted signature require separate review.

Compare the original function, Lean and regenerated Perl on the product
of 20 raw values and 34 integer targets. The record stores the scalar
result (underscore for undef), list length and elements, warning counts
for each call and rejection in void context. List elements are validity,
string equality, numeric equality and truth. For example, "00" compares
numerically equal to zero and is true, while "0" is false.
See [wantarray](https://perldoc.perl.org/5.40.1/functions/wantarray),
[comparison operators](https://perldoc.perl.org/5.40.1/perlop) and
[scalar values](https://perldoc.perl.org/5.40.1/perldata).

The Lean claims concern the modeled validation rules. The numeric conversion
table and warning behavior are scoped to this finite domain. The tests
do not establish equivalence for arbitrary Perl strings, overloaded values,
locale settings or other Perl builds. Run `ruby test/ml50_perl_test.rb`
to check archived observations and token positions without launching Perl.

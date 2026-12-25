approve(Days) :- Days =< 500.
main :- (approve(500) -> writeln(1) ; writeln(0)).

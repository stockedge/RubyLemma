% Finite ordered relations. Avoid autoload so swi-prolog-core is sufficient.
choice([X|_], X).
choice([_|Xs], X) :- choice(Xs, X).

edge(Pairs, X, Y) :- choice(Pairs, [X,Y]).
path(Pairs, X, Z) :- edge(Pairs, X, Y), edge(Pairs, Y, Z).

main :-
    Facts = [[0,0],[0,1],[0,2],[1,0],[1,1],[1,2],[2,0],[2,1],[2,2]],
    ( choice(Facts, A), choice(Facts, B), choice(Facts, C), choice([0,1,2], X),
      Pairs = [A,B,C],
      findall(Z, path(Pairs, X, Z), Trace),
      sort(Trace, Answers),
      writeln([Pairs,X,Trace,Answers]),
      fail
    ; true
    ).

person(ann).
person(ben).
person(cy).
person(dan).
owner(ann, ann).
owner(ann, doc).
owner(ben, doc).
member_of(ann, team).
member_of(ben, team).
member_of(cy, team).
member_of(cy, audit).
member_of(dan, audit).
grant(team, doc).
grant(team, log).
grant(audit, log).
grant(audit, cy).
denied(ben, doc).
denied(cy, cy).
candidate(U, R, own) :- owner(U, R).
candidate(U, R, group) :- member_of(U, G), grant(G, R).
permit(U, R, P) :- person(U), candidate(U, R, P), \+ denied(U, R).
first(U, R, P) :- permit(U, R, P), !.

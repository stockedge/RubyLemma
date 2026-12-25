# Bare * / ** / & forward all three call channels through a method.
def receive_all(*values, **keywords)
  [values, keywords, yield]
end

def forward_all(*, **, &)
  receive_all(*, **, &)
end

p forward_all(1, 2, answer: 42) { 99 }

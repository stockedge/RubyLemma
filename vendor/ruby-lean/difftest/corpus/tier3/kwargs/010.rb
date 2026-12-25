# Anonymous ** captures incoming keyword arguments for forwarding to another
# method, including the empty keyword bundle.
def forward_keywords(**)
  receive_keywords(**)
end

def receive_keywords(**values)
  values[:answer]
end

p forward_keywords(answer: 42)
p forward_keywords

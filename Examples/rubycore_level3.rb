# A public, domain-neutral Level 3 fixture for the ruby-lean execution bridge.
def add_and_print(left, right)
  puts left + right
end

add_and_print(19, 23)

def forward_keywords(**)
  receive_keywords(**)
end

def receive_keywords(**values)
  values[:answer]
end

puts forward_keywords(answer: 42)
puts forward_keywords

# A case-match subject is evaluated once, and later patterns are skipped after
# the first successful === dispatch.
def subject
  puts "subject"
  2
end

result = case subject
in Integer
  :integer
in 2
  :literal
else
  :other
end
p result

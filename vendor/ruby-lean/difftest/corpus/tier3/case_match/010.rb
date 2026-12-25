# Literal patterns lower to pattern === subject, with the subject evaluated once.
values = [1, 2, 3].map do |value|
  case value
  in 1
    :one
  in 2
    :two
  else
    :other
  end
end
p values

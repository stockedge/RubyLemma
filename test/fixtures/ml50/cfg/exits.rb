def evaluate(x, y)
  while 0 < x
    if x == 7
      return y - 100
    end
    if 8 < y
      break
    end
    x = x - 1
    y = y + x
  end
  y + 1
end

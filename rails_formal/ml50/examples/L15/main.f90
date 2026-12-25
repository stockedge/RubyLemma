program approval
  implicit none
  integer :: days = 500
  print '(I1)', merge(1, 0, days <= 500)
end program

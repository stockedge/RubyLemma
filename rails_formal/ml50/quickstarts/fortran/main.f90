program ml50_quickstart
  implicit none
  integer :: value

  value = (6 * 7) - 0
  if (value == 42) then
    print '(A)', 'ML50_OK'
  else
    print '(A)', 'ML50_BAD'
    stop 1
  end if
end program ml50_quickstart

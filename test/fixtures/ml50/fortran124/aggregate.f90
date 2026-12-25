pure subroutine aggregate(a, i, j, total, picked, column, quotient, single, average, inside)
  use iso_fortran_env, only: int32, int64, real32, real64
  implicit none
  integer(int32), intent(in) :: a(2,3), i, j
  integer(int64), intent(out) :: total, picked, column, quotient
  real(real32), intent(out) :: single
  real(real64), intent(out) :: average
  logical, intent(out) :: inside
  total = sum(int(a, int64))
  picked = a(i,j)
  column = sum(int(a(:,j), int64))
  quotient = total / 6_int64
  single = real(total, real32) / 6.0_real32
  average = real(total, real64) / 6.0_real64
  inside = average >= -10.0_real64 .and. average <= 10.0_real64
end subroutine aggregate

program check_matrix
  use iso_fortran_env, only: int32, int64, real32, real64
  use ieee_arithmetic
  implicit none
  integer(int64) :: x(8), total, picked, column, quotient
  integer :: n, k
  real(real32) :: single
  real(real64) :: average
  logical :: inside
  if (storage_size(0_int32) /= 32 .or. storage_size(0_int64) /= 64) error stop 1
  if (.not. ieee_support_datatype(single) .or. .not. ieee_support_datatype(average)) error stop 2
  call ieee_set_rounding_mode(ieee_nearest)
  read(*,*) n
  do k = 1,n
    read(*,*) x
    if (.not. valid(x)) then
      write(*,'(A)') 'guard'
      cycle
    end if
    call aggregate(reshape(int(x(1:6), int32), [2,3]), int(x(7),int32), int(x(8),int32), &
      total, picked, column, quotient, single, average, inside)
    write(*,'(6(I0,1X),I0)') total, picked, column, quotient, transfer(single,0_int32), &
      transfer(average,0_int64), merge(1,0,inside)
  end do
contains
!ROUTINES
end program check_matrix

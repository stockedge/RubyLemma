! Built as Fortran 2018 with int32. Neither undefined operation is executed.
program fortran_oracle
  use, intrinsic :: iso_fortran_env, only: int32, int64
  implicit none

  integer(int32), volatile :: divisor, maximum
  integer(int32), pointer :: missing => null()
  integer(int32) :: calls, neg_lhs, neg_rhs
  logical :: left, sc_result, control_result
  character(len=7) :: unicode_bytes

  calls = 0_int32
  divisor = 0_int32
  maximum = huge(0_int32)
  if (maximum /= 2147483647_int32) stop 1
  if (divisor /= 0_int32 .or. int(maximum, int64) + 1_int64 <= int(maximum, int64)) stop 2
  if (associated(missing)) stop 3

  neg_lhs = -3_int32 / 2_int32
  neg_rhs = 3_int32 / (-2_int32)

  left = .false.
  if (left) then
    sc_result = touch()
  else
    sc_result = .false.
  end if
  if (sc_result .or. calls /= 0_int32) stop 4

  if (.true.) then
    control_result = touch()
  else
    control_result = .false.
  end if
  if (.not. control_result .or. calls /= 1_int32) stop 5

  unicode_bytes = char(231) // char(140) // char(171) // char(240) // char(159) // char(153) // char(130)
  write(*, '(A,I0,A,I0,A,A,A)') &
    '{"neg_lhs":', neg_lhs, ',"neg_rhs":', neg_rhs, &
    ',"zero":"undefined_division","max_plus_one":"undefined_overflow","null":null,"short_circuit":[false,0],"unicode":"', &
    unicode_bytes, '"}'

contains
  logical function touch()
    calls = calls + 1_int32
    touch = .true.
  end function touch
end program fortran_oracle

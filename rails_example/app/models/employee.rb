# frozen_string_literal: true

# SAMPLE ONLY: records live in a process-local Hash and the leave lock is a process-local Mutex.
# With more than one process (Puma workers, several hosts) neither serializes anything. Replace
# this with an ActiveRecord model whose leave consumption runs under a row lock
# (`lock!` / SELECT ... FOR UPDATE) or an optimistic `lock_version`, and whose idempotency key
# (see LeaveRequest) is protected by a unique index.
class Employee
  class NotFoundError < StandardError; end
  class DuplicateIdError < StandardError; end

  @store = {}
  @store_mutex = Mutex.new

  class << self
    def reset_store!
      @store_mutex.synchronize { @store.clear }
    end

    # Silent overwrite would let anyone who controls an id replace another employee's record.
    def register(employee)
      @store_mutex.synchronize do
        raise DuplicateIdError, "Employee #{employee.id} already registered" if @store.key?(employee.id)

        @store[employee.id] = employee
      end
    end

    def find(id)
      key = StrictNat.parse(id, "employee id")
      @store_mutex.synchronize do
        @store.fetch(key) { raise NotFoundError, "Employee not found" }
      end
    rescue StrictNat::InvalidError
      raise NotFoundError, "Employee not found"
    end
  end

  attr_reader :id, :name, :role_kind, :department, :tenure_months,
              :annual_leave_total, :leave_used, :employment_kind,
              :base_monthly, :hourly_rate, :daily_rate, :overtime_rate

  def initialize(
    id:,
    name:,
    role_kind:,
    department:,
    tenure_months:,
    annual_leave_total:,
    leave_used: 0,
    employment_kind: :full_time,
    base_monthly: 0,
    hourly_rate: 0,
    daily_rate: 0,
    overtime_rate: 0,
    register_in_store: true
  )
    @id = LeanRuntime.nat!(id, "id")
    # `find` parses ids through StrictNat, so an id above its limit could be stored but never looked up.
    raise ArgumentError, "id must be at most #{StrictNat::NAT_MAX}" if @id > StrictNat::NAT_MAX
    @name = name
    @role_kind = role_kind.to_sym
    @department = DepartmentName.normalize(department, "department")
    @tenure_months = tenure_months
    @annual_leave_total = annual_leave_total
    @leave_used = LeanRuntime.nat!(leave_used, "leave_used")
    @employment_kind = employment_kind.to_sym
    @base_monthly = base_monthly
    @hourly_rate = hourly_rate
    @daily_rate = daily_rate
    @overtime_rate = overtime_rate
    @leave_mutex = Mutex.new
    Employee.register(self) if register_in_store
  end

  # Callers must hold `with_leave_lock`, otherwise the read-modify-write loses updates.
  def consume_leave_days!(days)
    @leave_used = LeanRuntime.nat!(@leave_used + LeanRuntime.nat!(days, "days"), "leave_used")
  end

  def with_leave_lock(&block)
    @leave_mutex.synchronize(&block)
  end

  def remaining_leave
    PaidLeave.remaining_leave(annual_leave_total, leave_used)
  end

  def to_verified_role
    case role_kind.to_sym
    when :admin then Authorization::Role::Admin.new
    when :manager then Authorization::Role::Manager.new(department)
    when :member then Authorization::Role::Member.new(department)
    else raise ArgumentError, "Unknown role_kind: #{role_kind.inspect}"
    end
  end

  def to_verified_leave_party
    Authorization::LeaveParty.new(id, to_verified_role)
  end

  def to_verified_employment_type
    case employment_kind.to_sym
    when :full_time then Payroll::EmploymentType::FullTime.new
    when :part_time then Payroll::EmploymentType::PartTime.new(hourly_rate)
    when :contractor then Payroll::EmploymentType::Contractor.new(daily_rate)
    else raise ArgumentError, "Unknown employment_kind: #{employment_kind.inspect}"
    end
  end
end

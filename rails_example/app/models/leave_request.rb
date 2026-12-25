# frozen_string_literal: true

# SAMPLE ONLY: process-local store. With more than one process, replace it with a table that has
# a UNIQUE index on (employee_id, request_key) and take the owner's row lock around the
# pending -> approved transition. Both guarantees below rest on the caller holding
# `Employee#with_leave_lock`, which does not span processes.
class LeaveRequest
  class NotFoundError < StandardError; end
  class IdempotencyConflictError < StandardError; end
  class AlreadyApprovedError < StandardError; end

  # Client-chosen retry token. Bounded and restricted so it is safe to store and log.
  REQUEST_KEY_PATTERN = /\A[A-Za-z0-9_-]{1,64}\z/

  @store = {}
  @next_id = 1
  @store_mutex = Mutex.new

  class << self
    def reset_store!
      @store_mutex.synchronize do
        @store.clear
        @next_id = 1
      end
    end

    def create_pending!(employee_id:, requested_days:, request_key:)
      @store_mutex.synchronize do
        request = new(id: @next_id, employee_id: employee_id, requested_days: requested_days, request_key: request_key)
        @next_id += 1
        @store[request.id] = request
      end
    end

    def find(id)
      key = StrictNat.parse(id, "request id")
      @store_mutex.synchronize do
        @store.fetch(key) { raise NotFoundError, "Leave request not found" }
      end
    rescue StrictNat::InvalidError
      raise NotFoundError, "Leave request not found"
    end

    def find_by_request_key(employee_id, request_key)
      @store_mutex.synchronize do
        @store.each_value.find { |r| r.employee_id == employee_id && r.request_key == request_key }
      end
    end
  end

  attr_reader :id, :employee_id, :requested_days, :request_key,
              :approved_by_id, :remaining_after, :leave_used_after

  def initialize(id:, employee_id:, requested_days:, request_key:)
    @id = id
    @employee_id = employee_id
    @requested_days = requested_days
    @request_key = request_key
    @approved_by_id = nil
  end

  def approved?
    !@approved_by_id.nil?
  end

  def status
    approved? ? "approved" : "pending"
  end

  # Reusing an idempotency key for a different request is a client bug, not a retry.
  def ensure_same_payload!(requested_days)
    return if self.requested_days == requested_days

    raise IdempotencyConflictError, "idempotency_key already used for a different request"
  end

  # Must run under the owner's leave lock, together with the balance update it records.
  def mark_approved!(approver_id:, remaining_after:, leave_used_after:)
    raise AlreadyApprovedError, "Leave request #{id} is already approved" if approved?

    @approved_by_id = approver_id
    @remaining_after = remaining_after
    @leave_used_after = leave_used_after
  end
end

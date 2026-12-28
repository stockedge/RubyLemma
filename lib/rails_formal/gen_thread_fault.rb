# frozen_string_literal: true
module RailsFormal
  module GenThreadFault
    CLASSES = [RuntimeError,ArgumentError,TypeError,RangeError,ZeroDivisionError,IndexError,KeyError].to_h { |c| [c.name,c] }.freeze
    TIMED = %w[join_poll join_branch save_poll].freeze
    OPS = (%w[lock unlock read inc write add join raise save_handle copy_handle join_saved
              branch_saved branch_memory skip guarded_join] + TIMED).freeze

    DB_OPS = %w[begin rollback commit savepoint rollback_to release db_add].freeze
    def self.delivery_supported?(threads)
      allowed = DB_OPS + %w[enqueue recover publish once attempt raise]
      threads.all? { |program| program.all? { |cmd| allowed.include?(cmd.first) } }
    end

    def self.supported?(threads,transactions:false)
      allowed = transactions ? OPS + DB_OPS : OPS
      threads.all? { |program| program.all? { |cmd| allowed.include?(cmd.first) } }
    end
  end
end

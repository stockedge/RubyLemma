# frozen_string_literal: true

module ML50IR
  # Ruby reference implementation of ML50IR.Memory.  It is intentionally a
  # second implementation: the Lean module is checked by the kernel and this
  # class is compared against the same fixtures and against real C/Rust tools.
  module Memory
    UB_KINDS = %i[
      use_after_free out_of_bounds uninitialized_read double_free invalid_pointer
      use_after_move aliasing_violation borrow_conflict null_dereference
    ].freeze

    UNSUPPORTED_OPS = {
      "realloc" => "realloc is outside the bounded allocator model",
      "volatile_read" => "volatile access is outside the memory model",
      "volatile_write" => "volatile access is outside the memory model",
      "atomic_cas" => "atomics are outside the memory model",
      "foreign_call" => "foreign calls are outside the memory model",
      "longjmp" => "longjmp is outside the memory model",
      "pointer_to_int" => "pointer-to-int casts are outside the memory model",
      "pointer_arith" => "pointer arithmetic is outside the bounded block model"
    }.freeze

    Block = Struct.new(:id, :size, :live, :bytes, keyword_init: true)

    class Mem
      attr_reader :blocks, :next_id

      def initialize
        @blocks = []
        @next_id = 0
      end

      def self.failure_ub(kind)
        { "ok" => false, "ub" => kind.to_s }
      end

      def self.failure_unsupported(reason)
        { "ok" => false, "unsupported" => reason }
      end

      def find_block(id)
        @blocks.find { |block| block.id == id }
      end

      def replace_block(block)
        @blocks = @blocks.map { |old| old.id == block.id ? block : old }
      end

      def alloc(size)
        return self.class.failure_unsupported("zero-size allocation is implementation-defined") if size.zero?
        return self.class.failure_unsupported("allocation exceeds bounded model") if size > 4096

        id = @next_id
        @next_id += 1
        @blocks.unshift(Block.new(id: id, size: size, live: true, bytes: Array.new(size)))
        { "ok" => true, "id" => id, "mem" => self }
      end

      def read(id, off)
        block = find_block(id)
        return self.class.failure_ub(:invalid_pointer) unless block
        return self.class.failure_ub(:use_after_free) unless block.live
        return self.class.failure_ub(:out_of_bounds) if off >= block.size

        value = block.bytes[off]
        return self.class.failure_ub(:uninitialized_read) if value.nil?

        { "ok" => true, "value" => value }
      end

      def write(id, off, value)
        block = find_block(id)
        return self.class.failure_ub(:invalid_pointer) unless block
        return self.class.failure_ub(:use_after_free) unless block.live
        return self.class.failure_ub(:out_of_bounds) if off >= block.size

        block.bytes[off] = value
        { "ok" => true }
      end

      def free(id)
        block = find_block(id)
        return self.class.failure_ub(:invalid_pointer) unless block
        return self.class.failure_ub(:double_free) unless block.live

        block.live = false
        { "ok" => true }
      end

      def alias?(id1, off1, len1, id2, off2, len2)
        id1 == id2 && off1 < off2 + len2 && off2 < off1 + len1
      end

      def run_steps(steps)
        steps.each do |step|
          op = step.fetch("op")
          result =
            case op
            when "alloc" then alloc(step.fetch("size"))
            when "write" then write(step.fetch("id"), step.fetch("off"), step.fetch("value"))
            when "read" then read(step.fetch("id"), step.fetch("off"))
            when "free" then free(step.fetch("id"))
            else self.class.failure_unsupported("unknown step #{op}")
            end
          return result unless result["ok"]
        end
        { "ok" => true }
      end
    end

    module_function

    def run_case(test_case)
      mem = Mem.new
      steps = test_case.fetch("steps", [])
      result = mem.run_steps(steps)
      if test_case["op"]
        result = case test_case["op"]
                 when "alloc" then mem.alloc(test_case.fetch("size"))
                 when "read" then mem.read(test_case.fetch("id"), test_case.fetch("off"))
                 when "write" then mem.write(test_case.fetch("id"), test_case.fetch("off"), test_case.fetch("value"))
                 when "free" then mem.free(test_case.fetch("id"))
                 else Mem.failure_unsupported(UNSUPPORTED_OPS.fetch(test_case["op"], "unknown op"))
                 end
      end
      classify(result)
    end

    def classify(result)
      if result["ok"]
        { "status" => "ok", "value" => result["value"], "id" => result["id"] }
      elsif result["ub"]
        { "status" => "ub", "ub" => result["ub"] }
      else
        { "status" => "unsupported", "reason" => result["unsupported"] }
      end
    end

    def op_support(op)
      return { "status" => "ok" } if %w[alloc read write free].include?(op)

      reason = UNSUPPORTED_OPS[op]
      reason ? { "status" => "unsupported", "reason" => reason } : { "status" => "unsupported", "reason" => "unknown op" }
    end

    # Separate profiles: no method converts one into the other.
    C_PROFILE = {
      "kind" => "c-pointer",
      "strict_aliasing_modeled" => false,
      "provenance_modeled" => false,
      "null_deref_is_ub" => true,
      "out_of_bounds_is_ub" => true,
      "use_after_free_is_ub" => true,
      "uninitialized_read_is_ub" => true,
      "volatile_modeled" => false,
      "atomics_modeled" => false
    }.freeze

    RUST_PROFILE = {
      "kind" => "rust-borrow",
      "borrow_check" => true,
      "aliasing_xor" => true,
      "moves_tracked" => true,
      "unsafe_modeled" => false,
      "interior_mutability_modeled" => false
    }.freeze

    RustBox = Struct.new(:id, :state, :count, keyword_init: true)

    def failure(kind, detail = nil)
      { "ok" => false, "ub" => kind.to_s, "detail" => detail }
    end

    def success(value = nil)
      { "ok" => true, "value" => value }
    end

    def rust_fresh(id = 0)
      RustBox.new(id: id, state: :owned)
    end

    def move_box(box)
      return failure(:use_after_move) unless box.state == :owned

      box.state = :moved
      success(box)
    end

    def shared_borrow(box)
      case box.state
      when :owned
        box.state = :shared
        box.count = 1
        success(box)
      when :shared
        box.count = (box.count || 1) + 1
        success(box)
      else
        failure(:borrow_conflict)
      end
    end

    def mut_borrow(box)
      return failure(:borrow_conflict) unless box.state == :owned

      box.state = :mut_borrowed
      success(box)
    end

    def move_twice
      box = rust_fresh
      first = move_box(box)
      return first unless first["ok"]

      move_box(box)
    end

    def shared_then_move
      box = rust_fresh
      first = shared_borrow(box)
      return first unless first["ok"]

      move_box(box)
    end

    def shared_then_mut
      box = rust_fresh
      first = shared_borrow(box)
      return first unless first["ok"]

      mut_borrow(box)
    end

    def profile_kind(profile)
      profile.fetch("kind")
    end

    # ASan does not detect uninitialised reads.  Claiming it does would be a
    # false positive; only a real MemorySanitizer/Valgrind probe can back the
    # native side of this criterion.
    def native_uninit_status(toolchain)
      if toolchain.dig("wsl_valgrind", "available")
        { "status" => "available_but_not_integrated",
          "reason" => "valgrind is present but this bounded runner has no uninit probe" }
      else
        { "status" => "blocked",
          "reason" => "MemorySanitizer/Valgrind absent; uninitialised-read detection is neutral-IR only" }
      end
    end
  end
end

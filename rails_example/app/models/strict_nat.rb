# frozen_string_literal: true

# Single entry point for turning untrusted ids and counts into a Lean `Nat`.
# Controllers and models share it so that "5_0", " 12 ", "+5" and huge numbers are rejected
# identically everywhere.
module StrictNat
  class InvalidError < StandardError; end

  # Why 10**12: every Nat from a request feeds multi-precision arithmetic and JSON output, and no
  # field in this app (days, hours, yen, ids) legitimately needs more digits.
  NAT_MAX = 10**12
  # Bounds the work done on a hostile string before the numeric range check runs.
  DIGITS_PATTERN = /\A\d{1,13}\z/

  INSTANCE_OF = Kernel.instance_method(:instance_of?)
  CLASS_OF = Kernel.instance_method(:class)

  module_function

  # The error message carries only the field name and the offending value's type, never the value.
  def parse(raw, field_name)
    nat =
      if INSTANCE_OF.bind_call(raw, Integer)
        raw
      elsif INSTANCE_OF.bind_call(raw, String) && DIGITS_PATTERN.match?(raw)
        Integer(raw, 10)
      else
        raise InvalidError, "#{field_name} must be a non-negative base-10 integer (got #{CLASS_OF.bind_call(raw)})"
      end
    raise InvalidError, "#{field_name} must be between 0 and #{NAT_MAX}" unless nat.between?(0, NAT_MAX)

    nat
  end
end

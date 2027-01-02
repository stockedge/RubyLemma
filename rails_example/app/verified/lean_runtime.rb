# frozen_string_literal: true

# Generated modules `require_relative` this file (or inline it with `--standalone`), so it can be
# loaded several times. Reuse an already loaded copy only if it is the same runtime version:
# silently keeping a stale or foreign LeanRuntime would make the boundary guards differ from the
# ones the generated code was emitted against.
if defined?(::LeanRuntime)
  unless defined?(::LeanRuntime::RUNTIME_VERSION) && ::LeanRuntime::RUNTIME_VERSION == 3
    raise "an incompatible LeanRuntime is already loaded (this generated code needs RUNTIME_VERSION 3)"
  end
else
module LeanRuntime
  RUNTIME_VERSION = 3

  # Upper bound on the String bytesize and Array length accepted at the boundary (str!/array!),
  # so a request cannot make every guard walk an arbitrarily large payload.
  MAX_INPUT_SIZE = 1 << 24

  # Upper bound, in bits, on the result of Nat `^` and `<<` (see nat_pow/nat_shl).
  MAX_NAT_BITS = 1 << 24

  # Raised when a non-tail recursion exhausts the Ruby VM stack. Not a SystemStackError so that
  # `rescue StandardError` (e.g. Rails `rescue_from`) can handle it.
  class StackDepthError < StandardError
    def initialize(function_name)
      super("Lean function `#{function_name}` exceeded the Ruby stack depth " \
            "(non-tail recursion is bounded by the Ruby VM stack)")
    end
  end

  class NatLimitError < ArgumentError; end

  # Raised by the guard of a recursive type when an Array reachable from the input contains itself.
  class CircularInputError < ArgumentError; end

  # The unbound methods below are called through `bind_call` so that a value which defines its own
  # `instance_of?`, `class`, `dup`, ... cannot lie to the guards.
  INSTANCE_OF = Kernel.instance_method(:instance_of?)
  CLASS_OF = Kernel.instance_method(:class)
  MODULE_NAME = Module.instance_method(:name)
  ARRAY_DUP = Array.instance_method(:dup)
  ARRAY_SIZE = Array.instance_method(:size)
  STRING_BYTESIZE = String.instance_method(:bytesize)
  STRING_ENCODING = String.instance_method(:encoding)
  STRING_VALID_ENCODING = String.instance_method(:valid_encoding?)
  STRING_DUP = String.instance_method(:dup)
  OBJECT_FROZEN = Kernel.instance_method(:frozen?)
  DATA_DECONSTRUCT = Data.instance_method(:deconstruct)

  module Option
    None = Data.define
    Some = Data.define(:value)
  end

  Prod = Data.define(:fst, :snd)

  # A tail call between methods of one recursion cycle, bounced by run_tail_calls.
  TailCall = Data.define(:target, :args)

  # Never inspects the value: a boundary error message must not run user-defined `inspect` or
  # copy a huge payload into an exception (and from there into logs).
  def self.describe_input(value)
    label = MODULE_NAME.bind_call(CLASS_OF.bind_call(value)) || "anonymous class"
    if INSTANCE_OF.bind_call(value, String)
      "#<#{label} bytesize=#{STRING_BYTESIZE.bind_call(value)}>"
    elsif INSTANCE_OF.bind_call(value, Array)
      "#<#{label} size=#{ARRAY_SIZE.bind_call(value)}>"
    else
      "#<#{label}>"
    end
  end

  # ActiveSupport's String#blank? predicate for UTF-8 strings, kept available to generated code
  # even when it runs outside Rails.
  def self.string_blank?(value)
    value.match?(/\A[[:space:]]*\z/)
  end

  def self.nat!(value, name = "value")
    unless INSTANCE_OF.bind_call(value, Integer)
      raise ArgumentError, "#{name} must be a non-negative Integer (Lean Nat), got #{describe_input(value)}"
    end
    raise ArgumentError, "#{name} must be a non-negative Integer (Lean Nat), got a negative Integer" if value < 0

    value
  end

  def self.int!(value, name = "value")
    unless INSTANCE_OF.bind_call(value, Integer)
      raise ArgumentError, "#{name} must be an Integer (Lean Int), got #{describe_input(value)}"
    end
    value
  end

  def self.bool!(value, name = "value")
    unless true.equal?(value) || false.equal?(value)
      raise ArgumentError, "#{name} must be a Boolean (Lean Bool), got #{describe_input(value)}"
    end
    value
  end

  def self.str!(value, name = "value")
    unless INSTANCE_OF.bind_call(value, String)
      raise ArgumentError, "#{name} must be a valid UTF-8 String (Lean String), got #{describe_input(value)}"
    end
    if STRING_BYTESIZE.bind_call(value) > MAX_INPUT_SIZE
      raise ArgumentError, "#{name} exceeds MAX_INPUT_SIZE (#{MAX_INPUT_SIZE} bytes), got #{describe_input(value)}"
    end
    # Anything but UTF-8 is rejected on purpose, including US-ASCII: Lean's String is UTF-8, and
    # relabeling or transcoding here would hide mis-decoded input (for example a request body a
    # client or framework tagged ASCII-8BIT/US-ASCII) behind a value that merely looks valid.
    unless STRING_ENCODING.bind_call(value) == Encoding::UTF_8 && STRING_VALID_ENCODING.bind_call(value)
      raise ArgumentError, "#{name} must be a valid UTF-8 String (Lean String), got #{describe_input(value)}"
    end
    OBJECT_FROZEN.bind_call(value) ? value : STRING_DUP.bind_call(value).freeze
  end

  # Returns a private copy: callers freeze the result, which must not freeze the caller's array.
  def self.array!(value, name = "value")
    unless INSTANCE_OF.bind_call(value, Array)
      raise ArgumentError, "#{name} must be an Array (Lean List), got #{describe_input(value)}"
    end
    if ARRAY_SIZE.bind_call(value) > MAX_INPUT_SIZE
      raise ArgumentError, "#{name} exceeds MAX_INPUT_SIZE (#{MAX_INPUT_SIZE} elements), got #{describe_input(value)}"
    end
    ARRAY_DUP.bind_call(value)
  end

  def self.option!(value, name = "value")
    return Option::None.new if value.nil?

    unless INSTANCE_OF.bind_call(value, Option::None) || INSTANCE_OF.bind_call(value, Option::Some)
      raise ArgumentError, "#{name} must be LeanRuntime::Option::None or ::Some, got #{describe_input(value)}"
    end
    value
  end

  def self.prod!(value, name = "value")
    unless INSTANCE_OF.bind_call(value, Prod)
      raise ArgumentError, "#{name} must be LeanRuntime::Prod, got #{describe_input(value)}"
    end
    fst, snd = DATA_DECONSTRUCT.bind_call(value)
    if block_given?
      fst, snd = yield(fst, snd)
    end
    Prod.new(fst, snd)
  end

  # Describes the types the guard of a recursive ADT walks (see guard_adt!), as emitted into the
  # generated module's GUARD_SCHEMA. A type is one of
  #   :nat, :int, :bool, :str            checked by nat!/int!/bool!/str!
  #   :pass                              not guarded (Lean Unit, Prod-as-ADT), returned as is
  #   [:list, type], [:option, type], [:prod, fst_type, snd_type]
  #   [:adt, key]                        AdtShape under `key` in the schema
  # `flat` marks a constructor whose fields are all leaf types, which the walk checks without a frame.
  CtorShape = Data.define(:klass, :field_names, :field_types, :flat) do
    def initialize(klass:, field_names:, field_types:)
      super(klass: klass, field_names: field_names, field_types: field_types,
            flat: field_types.all?(Symbol))
    end
  end
  AdtShape = Data.define(:name, :ctors)

  def self.leaf!(value, type, name)
    case type
    when :nat then nat!(value, name)
    when :int then int!(value, name)
    when :bool then bool!(value, name)
    when :str then str!(value, name)
    else value
    end
  end

  # Checks and rebuilds (as frozen canonical copies) a value of a recursive type with an explicit
  # stack instead of Ruby recursion. A tree or expression type can nest far deeper than the Ruby VM
  # stack allows (about 8000 frames); a Ruby-recursive guard would reject such an input with
  # StackDepthError, and this one handles any depth the heap can hold. Generated guards recurse in
  # Ruby for ordinary inputs and come here only for deep ones (see guard_recursive!).
  #
  # Values are visited depth-first, fields left to right, so the first error reported is the one a
  # recursive guard would report. Frames only record the child being processed, so the error label
  # (`t.field_0.field_1[3]`) is built on demand by #to_s, which the `name` of nat!/str!/... calls
  # when a message is formatted. Building it eagerly at every level would cost O(depth^2) bytes.
  class RecursiveGuard
    Frame = Struct.new(:kind, :ctor, :child_types, :children, :out, :index, :cycle_key)
    PENDING = Object.new.freeze
    MAX_LABEL_SEGMENTS = 32

    def initialize(shapes, root_label)
      @shapes = shapes
      @root_label = root_label
      @stack = []
      @open_arrays = nil
      @flat_ctor = nil
      @flat_index = 0
    end

    def guard_adt(value, key)
      drive(enter_adt(value, key))
    end

    # Path from the root to the value being checked, e.g. `t.field_0[3].value`. Long paths keep only
    # their ends so a bad leaf of a very deep input does not put a megabyte into the message.
    def to_s
      flat_segment = @flat_ctor && ".#{@flat_ctor.field_names[@flat_index]}"
      if @stack.size <= MAX_LABEL_SEGMENTS
        "#{@root_label}#{@stack.map { |frame| segment(frame) }.join}#{flat_segment}"
      else
        half = MAX_LABEL_SEGMENTS / 2
        elided = @stack.size - MAX_LABEL_SEGMENTS
        "#{@root_label}#{@stack.first(half).map { |frame| segment(frame) }.join}" \
          "...(#{elided} more)..." \
          "#{@stack.last(half).map { |frame| segment(frame) }.join}#{flat_segment}"
      end
    end

    private

    def segment(frame)
      case frame.kind
      when :adt then ".#{frame.ctor.field_names[frame.index]}"
      when :list then "[#{frame.index}]"
      when :option then ".value"
      else frame.index.zero? ? ".fst" : ".snd"
      end
    end

    # Runs until the root value is done. `result` is either a finished value or PENDING, meaning
    # the last visit pushed a frame whose children have not been processed yet.
    def drive(result)
      stack = @stack
      until stack.empty?
        frame = stack.last
        children = frame.children
        out = frame.out
        out[frame.index] = result unless result.equal?(PENDING)
        types = frame.child_types
        uniform = frame.kind == :list
        index = frame.index
        result = nil
        while (index += 1) < children.size
          frame.index = index
          result = visit(children[index], uniform ? types : types[index])
          break if result.equal?(PENDING)

          out[index] = result
        end
        result = finish(stack.pop) unless result.equal?(PENDING)
      end
      result
    end

    def finish(frame)
      @open_arrays.delete(frame.cycle_key) if frame.cycle_key
      out = frame.out
      case frame.kind
      when :adt then frame.ctor.klass.new(*out)
      when :list then out.freeze
      when :option then Option::Some.new(value: out[0])
      else Prod.new(out[0], out[1])
      end
    end

    def visit(value, type)
      case type
      when Symbol then LeanRuntime.leaf!(value, type, self)
      else
        case type[0]
        when :list then enter_list(value, type[1])
        when :option then enter_option(value, type[1])
        when :prod then enter_prod(value, type[1], type[2])
        else enter_adt(value, type[1])
        end
      end
    end

    def enter_list(value, element_type)
      elements = LeanRuntime.array!(value, self)
      return elements.freeze if elements.empty?

      # Data is frozen, so a cycle can only close through an Array. Only the Arrays on the current
      # path count: a subtree shared by two parents is not a cycle.
      @open_arrays ||= {}.compare_by_identity
      raise CircularInputError, "#{self} contains itself (circular reference)" if @open_arrays.key?(value)

      @open_arrays[value] = true
      @stack.push(Frame.new(:list, nil, element_type, elements, elements, -1, value))
      PENDING
    end

    def enter_option(value, element_type)
      LeanRuntime.option!(value, self)
      return value unless INSTANCE_OF.bind_call(value, Option::Some)

      fields = DATA_DECONSTRUCT.bind_call(value)
      @stack.push(Frame.new(:option, nil, [element_type], fields, fields, -1, nil))
      PENDING
    end

    def enter_prod(value, fst_type, snd_type)
      pair = LeanRuntime.prod!(value, self)
      fields = DATA_DECONSTRUCT.bind_call(pair)
      @stack.push(Frame.new(:prod, nil, [fst_type, snd_type], fields, fields, -1, nil))
      PENDING
    end

    def enter_adt(value, key)
      shape = @shapes.fetch(key)
      ctors = shape.ctors
      ctor = nil
      position = 0
      while position < ctors.size
        candidate = ctors[position]
        if INSTANCE_OF.bind_call(value, candidate.klass)
          ctor = candidate
          break
        end
        position += 1
      end
      raise ArgumentError, "#{self} must be #{shape.name}, got #{LeanRuntime.describe_input(value)}" unless ctor

      types = ctor.field_types
      return ctor.klass.new if types.empty?

      fields = DATA_DECONSTRUCT.bind_call(value)
      return check_flat_fields(ctor, fields) if ctor.flat

      @stack.push(Frame.new(:adt, ctor, types, fields, fields, -1, nil))
      PENDING
    end

    # A constructor with only leaf fields needs no frame; @flat_* tells #to_s which field it is on.
    def check_flat_fields(ctor, fields)
      types = ctor.field_types
      @flat_ctor = ctor
      @flat_index = 0
      while @flat_index < types.size
        fields[@flat_index] = LeanRuntime.leaf!(fields[@flat_index], types[@flat_index], self)
        @flat_index += 1
      end
      @flat_ctor = nil
      ctor.klass.new(*fields)
    end
  end

  # Boundary guard of an ADT that is part of a type cycle: same contract as the generated
  # `_guard_*!` methods of the other ADTs, but safe for inputs nested deeper than the Ruby stack.
  # `shapes` is the module's GUARD_SCHEMA and `key` names `value`'s ADT in it.
  def self.guard_adt!(value, shapes, key, name = "value")
    RecursiveGuard.new(shapes, name).guard_adt(value, key)
  end

  # Thrown by a generated `_bounded_guard_*!` method (a plain Ruby-recursive guard, about twice as
  # fast as the explicit-stack walk) once the input nests deeper than MAX_BOUNDED_GUARD_DEPTH, far
  # below the Ruby VM stack limit.
  DEEP_INPUT = :lean_deep_input
  # Keep the recursive fast path comfortably below Windows Ruby's effective VM stack limit. The
  # generated recursive guard uses several Ruby frames per ADT level, so 256 levels can overflow
  # before this guard gets a chance to hand deep inputs to RecursiveGuard.
  MAX_BOUNDED_GUARD_DEPTH = 100

  # Entry of the guard of a recursive ADT: runs the block (the bounded guard), and checks an input
  # that was too deep for it from scratch with the explicit-stack walk, which reports the same first
  # error the bounded guard would have.
  def self.guard_recursive!(shapes, key, value, name)
    catch(DEEP_INPUT) { return yield }
    guard_adt!(value, shapes, key, name)
  end

  # Runs a tail-call cycle without growing the Ruby stack: each step either returns the final
  # value or a TailCall naming the next private `_step_*` method of the same cycle.
  def self.run_tail_calls(receiver, result)
    while INSTANCE_OF.bind_call(result, TailCall)
      target, args = DATA_DECONSTRUCT.bind_call(result)
      result = receiver.__send__(target, *args)
    end
    result
  end

  def self.nat_div(a, b)
    b == 0 ? 0 : a / b
  end

  def self.nat_mod(a, b)
    b == 0 ? a : a % b
  end

  # Why a limit exists at all: the Lean model (and the proved `RubySem`) treats Nat `^` and `<<` as
  # total functions on unbounded naturals, but real Ruby spends time and memory proportional to the
  # result: `2 ** (10**9)` takes seconds, `1 << 2**64` raises NoMemoryError (which is not a
  # StandardError), and Ruby 3.3 and earlier return Float::INFINITY for huge exponents. This is a
  # boundary guard in the runtime, not part of the verified semantics: it turns the cases the model
  # cannot represent in finite resources into an immediate, rescuable error.
  def self.nat_pow(base, exponent)
    return 1 if exponent == 0
    return base if base <= 1

    # (bit_length - 1) * exponent is a lower bound on the result's bit length.
    if (base.bit_length - 1) * exponent >= MAX_NAT_BITS
      raise NatLimitError, "Nat exponentiation result would exceed MAX_NAT_BITS (#{MAX_NAT_BITS} bits)"
    end
    result = base**exponent
    raise NatLimitError, "Nat exponentiation did not produce an Integer" unless INSTANCE_OF.bind_call(result, Integer)
    # The early check above is only a lower bound, so a result just past MAX_NAT_BITS can get here.
    if result.bit_length > MAX_NAT_BITS
      raise NatLimitError, "Nat exponentiation result exceeds MAX_NAT_BITS (#{MAX_NAT_BITS} bits)"
    end

    result
  end

  def self.nat_shl(value, shift)
    return value if value == 0 || shift == 0

    if value.bit_length + shift > MAX_NAT_BITS
      raise NatLimitError, "Nat left shift result would exceed MAX_NAT_BITS (#{MAX_NAT_BITS} bits)"
    end
    value << shift
  end

  def self.int_ediv(a, b)
    return 0 if b == 0
    b > 0 ? (a / b) : -(a / (-b))
  end

  def self.int_emod(a, b)
    b == 0 ? a : a % b.abs
  end
end
end

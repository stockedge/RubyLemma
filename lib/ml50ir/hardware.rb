# frozen_string_literal: true

module ML50IR
  # Ruby reference implementation for ML50IR.Hardware.
  module Hardware
    module_function

    LOGIC4 = %i[l0 l1 lx lz].freeze

    AND4 = {
      l0: { l0: :l0, l1: :l0, lx: :l0, lz: :l0 },
      l1: { l0: :l0, l1: :l1, lx: :lx, lz: :lx },
      lx: { l0: :l0, l1: :lx, lx: :lx, lz: :lx },
      lz: { l0: :l0, l1: :lx, lx: :lx, lz: :lz }
    }.freeze

    OR4 = {
      l1: { l0: :l1, l1: :l1, lx: :l1, lz: :l1 },
      l0: { l0: :l0, l1: :l1, lx: :lx, lz: :lx },
      lx: { l0: :lx, l1: :l1, lx: :lx, lz: :lx },
      lz: { l0: :lx, l1: :l1, lx: :lx, lz: :lz }
    }.freeze

    NOT4 = { l0: :l1, l1: :l0, lx: :lx, lz: :lx }.freeze

    def and4(a, b) = AND4.fetch(a).fetch(b)
    def or4(a, b) = OR4.fetch(a).fetch(b)
    def not4(a) = NOT4.fetch(a)

    def env_get(env, wire)
      pair = env.find { |entry| entry[0] == wire }
      pair ? pair[1] : :lx
    end

    def eval_gate(env, gate)
      case gate.fetch("op")
      when "and" then and4(env_get(env, gate.fetch("a")), env_get(env, gate.fetch("b")))
      when "or" then or4(env_get(env, gate.fetch("a")), env_get(env, gate.fetch("b")))
      when "not" then not4(env_get(env, gate.fetch("a")))
      else :lx
      end
    end

    def gate_value(gates, env, wire)
      gate = gates.find { |candidate| candidate.fetch("out") == wire }
      gate ? eval_gate(env, gate) : env_get(env, wire)
    end

    def delta_step(gates, env)
      updated = env.map { |wire, _value| [wire, gate_value(gates, env, wire)] }
      missing = gates.reject { |gate| env.any? { |wire, _value| wire == gate.fetch("out") } }
                      .map { |gate| [gate.fetch("out"), eval_gate(env, gate)] }
      updated + missing
    end

    def settle(fuel, gates, env)
      return [env, false] if fuel.zero?

      next_env = delta_step(gates, env)
      next_env == env ? [env, true] : settle(fuel - 1, gates, next_env)
    end

    def output_wires(gates) = gates.map { |gate| gate.fetch("out") }

    def has_duplicate(wires)
      wires.uniq.length != wires.length
    end

    def analyze_drivers(gates)
      if has_duplicate(output_wires(gates))
        { "status" => "unsupported", "reason" => "multiple drivers are outside the neutral model" }
      else
        { "status" => "ok" }
      end
    end

    ACYCLIC_GATES = [
      { "out" => 1, "op" => "not", "a" => 0, "b" => 0 },
      { "out" => 2, "op" => "and", "a" => 1, "b" => 3 }
    ].freeze

    ACYCLIC_INIT = [[0, :l1], [3, :l1], [1, :lx], [2, :lx]].freeze
    LOOP_GATES = [{ "out" => 1, "op" => "not", "a" => 1, "b" => 1 }].freeze
    LOOP_INIT = [[1, :l0]].freeze
    MULTI_DRIVER_GATES = [
      { "out" => 1, "op" => "and", "a" => 0, "b" => 0 },
      { "out" => 1, "op" => "or", "a" => 0, "b" => 0 }
    ].freeze

    CONSTRUCT_REASONS = {
      "inertial_delay" => "inertial delay is outside the neutral model",
      "transport_delay" => "transport delay is outside the neutral model",
      "arbitrary_interleaving" => "arbitrary process interleaving is outside the neutral model",
      "metastability" => "metastability is outside the neutral model",
      "multiple_clock_domains" => "multiple clock domains are outside the neutral model",
      "multiple_drivers" => "multiple drivers are outside the neutral model"
    }.freeze

    def construct_support(construct)
      return { "status" => "ok" } if %w[combinational sequential].include?(construct)

      reason = CONSTRUCT_REASONS[construct]
      reason ? { "status" => "unsupported", "reason" => reason } :
        { "status" => "unsupported", "reason" => "unknown construct" }
    end

    PLCState = Struct.new(:input, :safety, :output, :cycle, keyword_init: true)

    def scan(state)
      PLCState.new(input: state.input, safety: state.safety,
                   output: state.input && state.safety, cycle: state.cycle + 1)
    end

    def initial_plc
      PLCState.new(input: false, safety: false, output: false, cycle: 0)
    end

    PLC_INPUTS = [[true, true], [true, false], [false, true], [true, true]].freeze

    def scan_trace(state, inputs)
      inputs.map do |input, safety|
        state = scan(PLCState.new(input: input, safety: safety, output: state.output, cycle: state.cycle))
        state
      end
    end

    def invariant_holds?(state)
      !state.output || (state.input && state.safety)
    end

    def scan_preserves_invariant?
      [false, true].product([false, true]).all? do |input, safety|
        state = scan(PLCState.new(input: input, safety: safety, output: false, cycle: 0))
        invariant_holds?(state)
      end
    end

    TwoState = Struct.new(:a, :b, keyword_init: true)

    def two_state0
      TwoState.new(a: true, b: false)
    end

    def sync_step(state)
      TwoState.new(a: state.b, b: state.a)
    end

    def async_step(state)
      a = state.b
      TwoState.new(a: a, b: a)
    end

    def update_order_differs?
      sync_step(two_state0) != async_step(two_state0)
    end

    def neutral_guarantee
      {
        "hardware_verified" => false,
        "vendor_simulator_verified" => false,
        "neutral_reference_simulator_verified" => true,
        "note" => "neutral reference simulator only; iverilog/verilator/yosys are probed separately"
      }
    end

    def vendor_simulator_status(toolchain)
      available = %w[iverilog verilator yosys].select { |name| toolchain.dig(name, "available") }
      if available.empty?
        { "status" => "blocked", "reason" => "iverilog/verilator/yosys are absent",
          "detail" => "no vendor HDL simulator differential was executed" }
      else
        { "status" => "available_but_not_integrated", "tools" => available,
          "reason" => "probe found a simulator, but this bounded runner has no vendor netlist adapter" }
      end
    end
  end
end

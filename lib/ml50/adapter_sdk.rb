# frozen_string_literal: true

require "json"
require "digest"
require "open3"
require "timeout"

module ML50
  module AdapterSDK
    class AdapterError < StandardError; end
    class UnsupportedSyntax < AdapterError; end
    class ProfileMismatch < AdapterError; end
    class SchemaViolation < AdapterError; end

    SCHEMA_VERSION = 1
    LOCAL_TIMEOUT_FACTOR_ENV = "ML50_LOCAL_TIMEOUT_FACTOR".freeze
    ALLOWED_TYPES = %w[int bool str option_int list_int].freeze
    ALLOWED_OPS = %w[add sub mul div mod eq lt le and or].freeze
    ALLOWED_DIV_MODES = %w[floor trunc binary64].freeze
    ALLOWED_INT_WIDTHS = %w[unbounded signed32 signed64 binary64].freeze
    ALLOWED_OVERFLOW_MODES = %w[arbitrary wrap ub_error panic binary64 promote_real].freeze
    ALLOWED_TRUTHINESS = %w[strict_bool pythonic rubyish ecmascript].freeze

    LANGUAGE_PROFILES = {
      "vbscript" => "vbscript_wsh",
      "assembly_language" => "assembly_x86_64",
      "fortran" => "fortran_2018",
      "lua" => "lua_5_4_8",
      "scala" => "scala_3_3_6",
      "kotlin" => "kotlin_2_2_21",
      "visual_basic" => "dotnet_vb_16_9",
      "perl" => "perl_5_42_integer",
      "ruby" => "ruby_4", "python" => "python_3_12", "go" => "go_1_22",
      "typescript" => "typescript_5", "javascript" => "javascript_es2024",
      "c" => "c_17", "cpp" => "cpp_20", "rust" => "rust_1", "java" => "java_21",
      "csharp" => "csharp_12", "sql" => "sqlite_3"
    }.freeze

    PROFILES = {
      "vbscript_wsh" => {
        "id" => "vbscript_wsh", "div_mode" => "trunc", "int_width" => "signed32",
        "overflow_mode" => "panic", "truthiness" => "strict_bool", "bool_as_int" => false
      },
      "assembly_x86_64" => {
        "id" => "assembly_x86_64", "div_mode" => "trunc", "int_width" => "signed64",
        "overflow_mode" => "wrap", "truthiness" => "strict_bool", "bool_as_int" => false
      },
      "fortran_2018" => {
        "id" => "fortran_2018", "div_mode" => "trunc", "int_width" => "signed32",
        "overflow_mode" => "ub_error", "truthiness" => "strict_bool", "bool_as_int" => false
      },
      "lua_5_4_8" => {
        "id" => "lua_5_4_8", "div_mode" => "floor", "int_width" => "signed64",
        "overflow_mode" => "wrap", "truthiness" => "rubyish", "bool_as_int" => false
      },
      "scala_3_3_6" => {
        "id" => "scala_3_3_6", "div_mode" => "trunc", "int_width" => "signed32",
        "overflow_mode" => "wrap", "truthiness" => "strict_bool", "bool_as_int" => false
      },
      "kotlin_2_2_21" => {
        "id" => "kotlin_2_2_21", "div_mode" => "trunc", "int_width" => "signed32",
        "overflow_mode" => "wrap", "truthiness" => "strict_bool", "bool_as_int" => false
      },
      "dotnet_vb_16_9" => {
        "id" => "dotnet_vb_16_9", "div_mode" => "trunc", "int_width" => "signed32",
        "overflow_mode" => "panic", "truthiness" => "strict_bool", "bool_as_int" => false
      },
      "perl_5_42_integer" => {
        "id" => "perl_5_42_integer", "div_mode" => "trunc", "int_width" => "signed64",
        "overflow_mode" => "wrap", "truthiness" => "strict_bool", "bool_as_int" => false
      },
      "ruby_4" => {
        "id" => "ruby_4", "div_mode" => "floor", "int_width" => "unbounded",
        "overflow_mode" => "arbitrary", "truthiness" => "rubyish", "bool_as_int" => false
      },
      "python_3_12" => {
        "id" => "python_3_12", "div_mode" => "floor", "int_width" => "unbounded",
        "overflow_mode" => "arbitrary", "truthiness" => "pythonic", "bool_as_int" => true
      },
      "go_1_22" => {
        "id" => "go_1_22", "div_mode" => "trunc", "int_width" => "signed64",
        "overflow_mode" => "wrap", "truthiness" => "strict_bool", "bool_as_int" => false
      },
      "typescript_5" => {
        "id" => "typescript_5", "div_mode" => "binary64", "int_width" => "binary64",
        "overflow_mode" => "binary64", "truthiness" => "ecmascript", "bool_as_int" => false
      },
      "javascript_es2024" => {
        "id" => "javascript_es2024", "div_mode" => "binary64", "int_width" => "binary64",
        "overflow_mode" => "binary64", "truthiness" => "ecmascript", "bool_as_int" => false
      },
      "c_17" => {
        "id" => "c_17", "div_mode" => "trunc", "int_width" => "signed32",
        "overflow_mode" => "ub_error", "truthiness" => "strict_bool", "bool_as_int" => true
      },
      "cpp_20" => {
        "id" => "cpp_20", "div_mode" => "trunc", "int_width" => "signed32",
        "overflow_mode" => "ub_error", "truthiness" => "strict_bool", "bool_as_int" => true
      },
      "rust_1" => {
        "id" => "rust_1", "div_mode" => "trunc", "int_width" => "signed64",
        "overflow_mode" => "panic", "truthiness" => "strict_bool", "bool_as_int" => false
      },
      "java_21" => {
        "id" => "java_21", "div_mode" => "trunc", "int_width" => "signed32",
        "overflow_mode" => "wrap", "truthiness" => "strict_bool", "bool_as_int" => false
      },
      "csharp_12" => {
        "id" => "csharp_12", "div_mode" => "trunc", "int_width" => "signed32",
        "overflow_mode" => "wrap", "truthiness" => "strict_bool", "bool_as_int" => false
      },
      "sqlite_3" => {
        "id" => "sqlite_3", "div_mode" => "trunc", "int_width" => "signed64",
        "overflow_mode" => "promote_real", "truthiness" => "strict_bool", "bool_as_int" => false
      }
    }.transform_values(&:freeze).freeze

    module_function

    def profile!(profile_id)
      PROFILES.fetch(profile_id.to_s) do
        raise ProfileMismatch, "unknown semantic profile: #{profile_id.inspect}"
      end
    end

    def validate_ir_packet!(packet, expected_profile_id: nil)
      raise SchemaViolation, "packet must be a Hash" unless packet.is_a?(Hash)
      raise SchemaViolation, "unsupported schema_version: #{packet['schema_version'].inspect}" unless packet["schema_version"].eql?(SCHEMA_VERSION)

      %w[language profile_id source_span types symbol_resolution ir sha256].each do |key|
        raise SchemaViolation, "missing required IR field: #{key}" unless packet.key?(key)
      end

      if expected_profile_id && packet["profile_id"] != expected_profile_id
        raise ProfileMismatch, "profile mismatch: expected #{expected_profile_id}, got #{packet['profile_id']}"
      end

      profile!(packet["profile_id"])
      unless LANGUAGE_PROFILES[packet["language"]] == packet["profile_id"]
        raise ProfileMismatch, "profile does not belong to the packet language"
      end
      span = packet["source_span"]
      unless span.is_a?(Hash) && span["start_line"].is_a?(Integer) && span["start_line"].positive? &&
             span["end_line"].is_a?(Integer) && span["end_line"] >= span["start_line"]
        raise SchemaViolation, "invalid source_span"
      end

      types = packet["types"]
      raise SchemaViolation, "types must be a Hash" unless types.is_a?(Hash)
      types.each do |var, ty|
        raise SchemaViolation, "unsupported type #{ty.inspect} for #{var}" unless ALLOWED_TYPES.include?(ty)
      end

      syms = packet["symbol_resolution"]
      raise SchemaViolation, "symbol_resolution must be a Hash" unless syms.is_a?(Hash)

      free = []
      validate_ir_node!(packet["ir"], free)
      resolved = syms.all? do |name, resolution|
        types.key?(name) && resolution.is_a?(Hash) && resolution["resolved"] == true && resolution["scope"] == "param"
      end
      unless resolved && syms.keys.sort_by(&:to_s) == free.uniq.sort
        raise SchemaViolation, "free variables require typed, resolved parameters"
      end

      body_without_hash = packet.reject { |k, _| k == "sha256" }
      expected_hash = Digest::SHA256.hexdigest(JSON.generate(canonical_sort(body_without_hash)))
      raise SchemaViolation, "IR packet sha256 mismatch" unless packet["sha256"] == expected_hash

      true
    end

    def build_ir_packet(language:, profile_id:, source_span:, types:, symbol_resolution:, ir:)
      payload = {
        "schema_version" => SCHEMA_VERSION,
        "language" => language.to_s,
        "profile_id" => profile_id.to_s,
        "source_span" => source_span,
        "types" => types,
        "symbol_resolution" => symbol_resolution,
        "ir" => ir
      }
      payload["sha256"] = Digest::SHA256.hexdigest(JSON.generate(canonical_sort(payload)))
      validate_ir_packet!(payload)
      payload
    end

    def validate_ir_node!(node, free = [], bound = [])
      raise SchemaViolation, "IR node must be a Hash" unless node.is_a?(Hash)

      case node["kind"]
      when "lit"
        raise SchemaViolation, "lit missing value" unless node.key?("value")
        value = node["value"]
        unless value.nil? || value.is_a?(Integer) || value.is_a?(String) || value == true || value == false ||
               (value.is_a?(Array) && value.all?(Integer))
          raise SchemaViolation, "unsupported literal type"
        end
      when "var"
        raise SchemaViolation, "var missing name" unless node["name"].is_a?(String) && !node["name"].empty?
        free << node["name"] unless bound.include?(node["name"])
      when "neg", "not"
        validate_ir_node!(node["expr"], free, bound)
      when "bin"
        op = node["op"]
        raise SchemaViolation, "unsupported bin op: #{op.inspect}" unless ALLOWED_OPS.include?(op)
        validate_ir_node!(node["lhs"], free, bound)
        validate_ir_node!(node["rhs"], free, bound)
      when "ite"
        %w[cond then else].each { |field| validate_ir_node!(node[field], free, bound) }
      when "let"
        raise SchemaViolation, "let missing name" unless node["name"].is_a?(String) && !node["name"].empty?
        validate_ir_node!(node["val"], free, bound)
        validate_ir_node!(node["body"], free, bound + [node["name"]])
      else
        raise UnsupportedSyntax, "unknown IR node kind: #{node['kind'].inspect}"
      end
    end

    # Canonical evaluator matching ML50.Core.eval in Lean
    def eval_ir(node, env, profile_id:, fuel: 256)
      prof = profile!(profile_id)
      validate_ir_node!(node)
      eval_node(node, env, prof, fuel)
    end

    def eval_node(node, env, prof, fuel)
      return { "status" => "err", "kind" => "out_of_fuel" } if fuel <= 0

      case node["kind"]
      when "lit"
        val = node["value"]
        val.is_a?(Integer) ? normalize_int(val, prof) : { "status" => "ok", "value" => val }
      when "var"
        name = node["name"]
        return { "status" => "err", "kind" => "unbound_var" } unless env.key?(name)
        value = env[name]
        value.is_a?(Integer) ? normalize_int(value, prof) : { "status" => "ok", "value" => value }
      when "neg"
        sub = eval_node(node["expr"], env, prof, fuel - 1)
        return sub unless sub["status"] == "ok"
        n = to_int(sub["value"], prof)
        return { "status" => "err", "kind" => "type_error" } if n.nil?
        normalize_int(-n, prof)
      when "not"
        sub = eval_node(node["expr"], env, prof, fuel - 1)
        return sub unless sub["status"] == "ok"
        t = truthy?(sub["value"], prof)
        return { "status" => "err", "kind" => "type_error" } if t.nil?
        { "status" => "ok", "value" => !t }
      when "bin"
        op = node["op"]
        if %w[ecmascript rubyish pythonic].include?(prof["truthiness"]) && %w[and or].include?(op)
          left = eval_node(node["lhs"], env, prof, fuel - 1)
          return left unless left["status"] == "ok"
          truth = truthy?(left.fetch("value"), prof)
          return { "status" => "err", "kind" => "type_error" } if truth.nil?
          return left if truth == (op == "or")

          return eval_node(node["rhs"], env, prof, fuel - 1)
        end
        if op == "and"
          lv = eval_node(node["lhs"], env, prof, fuel - 1)
          return lv unless lv["status"] == "ok"
          lt = truthy?(lv["value"], prof)
          return { "status" => "err", "kind" => "type_error" } if lt.nil?
          return { "status" => "ok", "value" => false } unless lt
          rv = eval_node(node["rhs"], env, prof, fuel - 1)
          return rv unless rv["status"] == "ok"
          rt = truthy?(rv["value"], prof)
          return { "status" => "err", "kind" => "type_error" } if rt.nil?
          return { "status" => "ok", "value" => rt }
        elsif op == "or"
          lv = eval_node(node["lhs"], env, prof, fuel - 1)
          return lv unless lv["status"] == "ok"
          lt = truthy?(lv["value"], prof)
          return { "status" => "err", "kind" => "type_error" } if lt.nil?
          return { "status" => "ok", "value" => true } if lt
          rv = eval_node(node["rhs"], env, prof, fuel - 1)
          return rv unless rv["status"] == "ok"
          rt = truthy?(rv["value"], prof)
          return { "status" => "err", "kind" => "type_error" } if rt.nil?
          return { "status" => "ok", "value" => rt }
        end

        lv = eval_node(node["lhs"], env, prof, fuel - 1)
        return lv unless lv["status"] == "ok"
        rv = eval_node(node["rhs"], env, prof, fuel - 1)
        return rv unless rv["status"] == "ok"

        if op == "eq"
          left, right = lv.fetch("value"), rv.fetch("value")
          if prof["bool_as_int"] && ((left.is_a?(Integer) && [true, false].include?(right)) ||
                                     (right.is_a?(Integer) && [true, false].include?(left)))
            return { "status" => "ok", "value" => to_int(left, prof) == to_int(right, prof) }
          end
          return { "status" => "ok", "value" => left == right }
        end

        a = to_int(lv["value"], prof)
        b = to_int(rv["value"], prof)
        return { "status" => "err", "kind" => "type_error" } if a.nil? || b.nil?

        case op
        when "lt" then { "status" => "ok", "value" => a < b }
        when "le" then { "status" => "ok", "value" => a <= b }
        when "add" then normalize_int(a + b, prof)
        when "sub" then normalize_int(a - b, prof)
        when "mul" then normalize_int(a * b, prof)
        when "div"
          return normalize_int(a.fdiv(b), prof) if prof["div_mode"] == "binary64"
          return { "status" => "ok", "value" => nil } if b.zero? && prof["id"] == "sqlite_3"
          return { "status" => "err", "kind" => "div_by_zero" } if b.zero?
          q = prof["div_mode"] == "floor" ? a.div(b) : trunc_div(a, b)
          normalize_int(q, prof)
        when "mod"
          if prof["div_mode"] == "binary64"
            return normalize_int(b.zero? || a.infinite? ? Float::NAN : a.remainder(b), prof)
          end
          return { "status" => "ok", "value" => nil } if b.zero? && prof["id"] == "sqlite_3"
          return { "status" => "err", "kind" => "div_by_zero" } if b.zero?
          return normalize_int(a % b, prof) if prof["div_mode"] == "floor"
          q = trunc_div(a, b)
          if prof["div_mode"] == "trunc"
            quotient = normalize_int(q, prof)
            return quotient if quotient["status"] == "err"
          end
          r = a - q * b
          normalize_int(r, prof)
        end
      when "ite"
        cv = eval_node(node["cond"], env, prof, fuel - 1)
        return cv unless cv["status"] == "ok"
        ct = truthy?(cv["value"], prof)
        return { "status" => "err", "kind" => "type_error" } if ct.nil?
        eval_node(ct ? node["then"] : node["else"], env, prof, fuel - 1)
      when "let"
        vv = eval_node(node["val"], env, prof, fuel - 1)
        return vv unless vv["status"] == "ok"
        eval_node(node["body"], env.merge(node["name"] => vv["value"]), prof, fuel - 1)
      end
    end

    def trunc_div(a, b)
      q = a.abs / b.abs
      (a < 0) ^ (b < 0) ? -q : q
    end

    def to_int(val, prof)
      return val.to_f if prof["int_width"] == "binary64" && (val.is_a?(Float) || val.is_a?(Integer))
      return val if val.is_a?(Integer)
      return (val ? 1 : 0) if prof["bool_as_int"] && (val == true || val == false)
      nil
    end

    def truthy?(val, prof)
      case prof["truthiness"]
      when "strict_bool"
        val == true || val == false ? val : nil
      when "rubyish"
        !(val == false || val.nil?)
      when "ecmascript"
        !(val.nil? || val == false || val == 0 || val == "" || (val.is_a?(Float) && val.nan?))
      when "pythonic"
        case val
        when true, false then val
        when nil then false
        when Integer then val != 0
        when String, Array then !val.empty?
        else true
        end
      end
    end

    def normalize_int(n, prof)
      if prof["int_width"] == "binary64"
        number = n.to_f
        # Match JSON's integral encoding, preserving negative zero inside the evaluator.
        negative_zero = number.zero? && (1.0 / number).negative?
        number = number.to_i if number.finite? && !negative_zero && number == number.to_i
        return { "status" => "ok", "value" => number }
      end
      bounds = case prof["int_width"]
               when "signed32" then [-2_147_483_648, 2_147_483_647]
               when "signed64" then [-9_223_372_036_854_775_808, 9_223_372_036_854_775_807]
               else nil
               end
      return { "status" => "ok", "value" => n } if bounds.nil?

      lo, hi = bounds
      return { "status" => "ok", "value" => n } if n >= lo && n <= hi

      case prof["overflow_mode"]
      when "arbitrary" then { "status" => "ok", "value" => n }
      when "ub_error" then { "status" => "err", "kind" => "overflow_ub" }
      when "panic" then { "status" => "err", "kind" => "overflow_panic" }
      when "promote_real" then { "status" => "ok", "value" => n.to_f }
      when "wrap"
        span = hi - lo + 1
        { "status" => "ok", "value" => ((n - lo) % span) + lo }
      end
    end

    def local_timeout_factor
      raw = ENV.fetch(LOCAL_TIMEOUT_FACTOR_ENV, "1")
      raise ArgumentError, "#{LOCAL_TIMEOUT_FACTOR_ENV} must be an integer from 1 through 10" unless
        raw.match?(/\A(?:[1-9]|10)\z/)

      raw.to_i
    end

    def implicit_timeout_seconds(default_seconds)
      default_seconds * local_timeout_factor
    end

    def implicit_timeout_ms(default_ms)
      default_ms * local_timeout_factor
    end

    def resolve_timeout_seconds(timeout_seconds, default_seconds:)
      timeout_seconds.nil? ? implicit_timeout_seconds(default_seconds) : timeout_seconds
    end

    def resolve_timeout_ms(timeout_ms, default_ms:)
      timeout_ms.nil? ? implicit_timeout_ms(default_ms) : timeout_ms
    end

    def run_sandboxed(argv, timeout_seconds: nil, stdin_data: nil)
      timeout_seconds = resolve_timeout_seconds(timeout_seconds, default_seconds: 10)
      Timeout.timeout(timeout_seconds) do
        out, err, status = Open3.capture3(*argv, stdin_data: stdin_data)
        { "status" => status.success? ? "ok" : "error", "exit_code" => status.exitstatus, "stdout" => out, "stderr" => err }
      end
    rescue Timeout::Error
      { "status" => "timeout", "exit_code" => nil, "stdout" => "", "stderr" => "timeout after #{timeout_seconds}s" }
    rescue Errno::ENOENT => e
      { "status" => "unavailable", "exit_code" => nil, "stdout" => "", "stderr" => e.message }
    end

    def canonical_sort(obj)
      case obj
      when Hash
        obj.keys.sort.each_with_object({}) { |k, h| h[k] = canonical_sort(obj[k]) }
      when Array
        obj.map { |v| canonical_sort(v) }
      else
        obj
      end
    end
  end
end

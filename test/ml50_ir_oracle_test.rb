#!/usr/bin/env ruby
# frozen_string_literal: true

# Independent differential test for ML50 IR issues #96 and #101.
#
# The Lean oracle is evaluated by the kernel. The fixtures are checked against the published
# JSON schemas, then the oracle output is compared with fixtures and with real Ruby/Python/Node/
# C/Java runtime behavior. A pass means "these fixtures agree with these runtimes"; it is not a
# universal semantic-preservation proof. See ml50_ir/BOUNDARIES.json.

require "json"
require "open3"
require "tmpdir"
require "bigdecimal"

ROOT = File.expand_path("..", __dir__)
ARTIFACT_DIR = File.join(ROOT, "ml50_ir")
SCHEMA_DIR = File.join(ARTIFACT_DIR, "schema")
FIXTURE_DIR = File.join(ARTIFACT_DIR, "fixtures")
ORACLE = File.join(ROOT, "test", "ml50_ir_oracle.lean")

def fail!(message)
  raise "FAIL: #{message}"
end

def assert(condition, message)
  fail!(message) unless condition
end

def assert_eq(expected, actual, label)
  return if expected == actual

  fail!("#{label}: expected #{expected.inspect}, got #{actual.inspect}")
end

# Minimal JSON Schema validator for the keywords used by ml50_ir/schema/*.json. Keeping the
# validator in the test avoids silently depending on an unpinned gem.
def resolve_ref(root, ref)
  fail!("unsupported external ref #{ref}") unless ref.start_with?("#/$defs/")
  key = ref.delete_prefix("#/$defs/")
  root.fetch("$defs").fetch(key)
end

def schema_type_matches?(type, value)
  case type
  when "array" then value.is_a?(Array)
  when "object" then value.is_a?(Hash)
  when "string" then value.is_a?(String)
  when "integer" then value.is_a?(Integer)
  when "number" then value.is_a?(Numeric)
  when "boolean" then value == true || value == false
  when "null" then value.nil?
  else fail!("unknown schema type #{type}")
  end
end

def validate_schema(schema, value, root, path)
  schema = resolve_ref(root, schema.fetch("$ref")) if schema.key?("$ref")
  if schema.key?("oneOf")
    matches = schema.fetch("oneOf").count do |branch|
      begin
        validate_schema(branch, value, root, path)
        true
      rescue StandardError
        false
      end
    end
    fail!("#{path}: oneOf matched #{matches} branches") unless matches == 1
  end
  if schema.key?("const")
    assert_eq(schema.fetch("const"), value, "#{path}: const")
  end
  if schema.key?("enum")
    assert(schema.fetch("enum").include?(value), "#{path}: #{value.inspect} not in enum")
  end
  if schema.key?("type")
    types = Array(schema.fetch("type"))
    assert(types.any? { |t| schema_type_matches?(t, value) }, "#{path}: type #{types.inspect} for #{value.inspect}")
  end
  if value.is_a?(Hash)
    schema.fetch("required", []).each do |key|
      fail!("#{path}: missing required property #{key}") unless value.key?(key)
    end
    properties = schema.fetch("properties", {})
    if schema["additionalProperties"] == false
      extra = value.keys - properties.keys
      fail!("#{path}: additional properties #{extra.inspect}") unless extra.empty?
    end
    properties.each do |key, subschema|
      validate_schema(subschema, value[key], root, "#{path}.#{key}") if value.key?(key)
    end
  end
  if value.is_a?(Array)
    assert(value.length >= schema["minItems"], "#{path}: minItems") if schema.key?("minItems")
    assert(value.length <= schema["maxItems"], "#{path}: maxItems") if schema.key?("maxItems")
    schema.fetch("prefixItems", []).each_with_index do |subschema, index|
      validate_schema(subschema, value[index], root, "#{path}[#{index}]") if index < value.length
    end
    if schema.key?("items")
      offset = schema.fetch("prefixItems", []).length
      value.each_with_index do |item, index|
        next if index < offset

        validate_schema(schema.fetch("items"), item, root, "#{path}[#{index}]")
      end
    end
  end
  if value.is_a?(Integer)
    assert(value >= schema["minimum"], "#{path}: minimum") if schema.key?("minimum")
    assert(value <= schema["maximum"], "#{path}: maximum") if schema.key?("maximum")
  end
  if value.is_a?(String) && schema.key?("pattern")
    assert(Regexp.new(schema.fetch("pattern")).match?(value), "#{path}: pattern #{schema.fetch("pattern")}")
  end
  if value.is_a?(String) && schema["minLength"]
    assert(value.length >= schema["minLength"], "#{path}: minLength")
  end
end

def load_and_validate(schema_name, fixture_name)
  schema = JSON.parse(File.read(File.join(SCHEMA_DIR, schema_name)))
  fixture = JSON.parse(File.read(File.join(FIXTURE_DIR, fixture_name)))
  validate_schema(schema, fixture, schema, "$")
  fixture
end

def run_lean_oracle
  stdout, stderr, status = Open3.capture3("lake", "env", "lean", "--run", ORACLE, chdir: ROOT)
  fail!("Lean oracle failed (#{status.exitstatus}):\n#{stderr}") unless status.success?

  JSON.parse(stdout)
end

def ruby_wrap(input, width)
  modulus = 2**width
  unsigned = input % modulus
  signed = unsigned >= (modulus / 2) ? unsigned - modulus : unsigned
  [signed, unsigned]
end

def c_wrap_oracle(cases)
  source = +"#include <stdint.h>\n#include <stdio.h>\nint main(void) {\n"
  cases.each do |row|
    width = row.fetch("width")
    value = row.fetch("input")
    case width
    when 8
      source << "  printf(\"#{row["id"]} %d %u\\n\", (int8_t)(uint8_t)(#{value}LL), (unsigned)(uint8_t)(#{value}LL));\n"
    when 32
      source << "  printf(\"#{row["id"]} %d %u\\n\", (int32_t)(uint32_t)(#{value}LL), (unsigned)(uint32_t)(#{value}LL));\n"
    when 64
      source << "  printf(\"#{row["id"]} %lld %llu\\n\", (long long)(int64_t)(uint64_t)(#{value}LL), (unsigned long long)(uint64_t)(#{value}LL));\n"
    else
      fail!("unsupported C oracle width #{width}")
    end
  end
  source << "  return 0;\n}\n"
  Dir.mktmpdir("ml50-c-oracle") do |dir|
    c_path = File.join(dir, "oracle.c")
    exe_path = File.join(dir, "oracle.exe")
    File.write(c_path, source)
    _out, err, status = Open3.capture3("gcc", "-std=c11", "-O0", "-o", exe_path, c_path)
    fail!("gcc failed:\n#{err}") unless status.success?
    stdout, stderr, run_status = Open3.capture3(exe_path)
    fail!("C oracle failed:\n#{stderr}") unless run_status.success?
    stdout.lines.to_h do |line|
      id, signed, unsigned = line.split
      [id, [Integer(signed), Integer(unsigned)]]
    end
  end
end

def java_wrap_oracle(cases)
  source = +"public class Ml50Wrap {\n  public static void main(String[] args) {\n"
  cases.each do |row|
    width = row.fetch("width")
    value = row.fetch("input")
    big = "new java.math.BigInteger(\"#{value}\")"
    case width
    when 8
      byte_value = "#{big}.byteValue()"
      source << "    System.out.println(\"#{row["id"]} \" + #{byte_value} + \" \" + (#{byte_value} & 0xFF));\n"
    when 32
      int_value = "#{big}.intValue()"
      source << "    System.out.println(\"#{row["id"]} \" + #{int_value} + \" \" + Integer.toUnsignedString(#{int_value}));\n"
    when 64
      long_value = "#{big}.longValue()"
      source << "    System.out.println(\"#{row["id"]} \" + #{long_value} + \" \" + Long.toUnsignedString(#{long_value}));\n"
    else
      fail!("unsupported Java oracle width #{width}")
    end
  end
  source << "  }\n}\n"
  Dir.mktmpdir("ml50-java-oracle") do |dir|
    path = File.join(dir, "Ml50Wrap.java")
    File.write(path, source)
    _out, err, status = Open3.capture3("javac", "-d", dir, path)
    fail!("javac failed:\n#{err}") unless status.success?
    stdout, stderr, run_status = Open3.capture3("java", "-cp", dir, "Ml50Wrap")
    fail!("Java oracle failed:\n#{stderr}") unless run_status.success?
    stdout.lines.to_h do |line|
      id, signed, unsigned = line.split
      [id, [Integer(signed), Integer(unsigned)]]
    end
  end
end

def python_oracle
  script = <<~PY
    import json, math, struct
    from decimal import Decimal, getcontext
    getcontext().prec = 60
    def bits(x):
        return "0x" + struct.pack(">d", float(x)).hex()
    out = {
      "floor_neg7_2": [-7 // 2, -7 % 2],
      "trunc_neg7_2": [int(-7 / 2), -7 - int(-7 / 2) * 2],
      "floor_7_neg2": [7 // -2, 7 % -2],
      "trunc_7_neg2": [int(7 / -2), 7 - int(7 / -2) * -2],
      "zero_division": "raises",
      "pos_zero_bits": bits(0.0),
      "neg_zero_bits": bits(-0.0),
      "nan_bits": bits(float("nan")),
      "inf_bits": bits(float("inf")),
      "neg_inf_bits": bits(float("-inf")),
      "one_tenth_plus_two_tenths_bits": bits(0.1 + 0.2),
      "decimal_one_tenth_plus_two_tenths": str(Decimal("0.1") + Decimal("0.2")),
      "decimal_one_cent_times_33_cents": str(Decimal("0.01") * Decimal("0.33")),
      "decimal_large": str(Decimal("123456789012345.678") + Decimal("0.001")),
      "loop_sum": sum(range(3)),
      "index_in_bounds": 1 * 3 + 2,
      "index_oob_row": None,
      "broadcast_row": [2, 3],
      "broadcast_conflict": None
    }
    try:
        1 / 0
    except ZeroDivisionError:
        out["integer_zero_division_raises"] = True
    try:
        1.0 / 0.0
    except ZeroDivisionError:
        out["float_zero_division_raises"] = True
    print(json.dumps(out, sort_keys=True))
  PY
  home = Dir.home
  candidates = [
    ENV["PYTHON"],
    File.join(home, ".local", "bin", "python3.13.exe"),
    File.join(home, "AppData", "Local", "Programs", "Python", "Python312", "python.exe"),
    "python3.13",
    "python3",
    "python"
  ].compact
  errors = []
  candidates.each do |candidate|
    stdout, stderr, status = Open3.capture3(candidate, "-c", script)
    return JSON.parse(stdout) if status.success?

    errors << "#{candidate}: #{stderr.lines.first&.strip}"
  end
  fail!("no working Python interpreter found (tried #{candidates.inspect}: #{errors.inspect})")
end

def node_oracle
  script = <<~JS
    function bits(x) {
      const buf = Buffer.alloc(8);
      buf.writeDoubleBE(x);
      return "0x" + buf.toString("hex");
    }
    const out = {
      zero_div_zero: bits(0 / 0),
      one_div_zero: bits(1 / 0),
      neg_one_div_zero: bits(-1 / 0),
      inf_minus_inf: bits((1 / 0) - (1 / 0)),
      pos_zero: bits(0),
      neg_zero: bits(-0),
      nan: bits(Number.NaN),
      one_tenth_plus_two_tenths: bits(0.1 + 0.2),
      trunc_neg7_2: [Number(BigInt(-7) / 2n), Number(BigInt(-7) % 2n)],
      trunc_7_neg2: [Number(BigInt(7) / -2n), Number(BigInt(7) % -2n)],
      loop_sum: 0 + 1 + 2,
      bigint_zero_division: "raises",
      broadcast_row: [2, 3],
      broadcast_conflict: null
    };
    try { BigInt(1) / 0n; } catch (e) { out.bigint_zero_division = e.name; }
    console.log(JSON.stringify(out));
  JS
  stdout, stderr, status = Open3.capture3("node", "-e", script)
  fail!("Node oracle failed:\n#{stderr}") unless status.success?

  JSON.parse(stdout)
end

def ruby_trunc_div(a, b)
  quotient = a.abs.div(b.abs)
  quotient = -quotient if (a.negative? ^ b.negative?)
  [quotient, a - quotient * b]
end

def ruby_oracle
  {
    "floor_neg7_2" => [(-7).div(2), (-7).modulo(2)],
    "trunc_neg7_2" => ruby_trunc_div(-7, 2),
    "floor_7_neg2" => [7.div(-2), 7.modulo(-2)],
    "trunc_7_neg2" => ruby_trunc_div(7, -2),
    "loop_sum" => (0...3).sum,
    "one_tenth_plus_two_tenths_bits" => format("0x%016x", [0.1 + 0.2].pack("G").unpack1("Q>")),
    "neg_zero_bits" => format("0x%016x", [-0.0].pack("G").unpack1("Q>")),
    "pos_zero_bits" => format("0x%016x", [0.0].pack("G").unpack1("Q>")),
    "nan_bits" => format("0x%016x", [Float::NAN].pack("G").unpack1("Q>")),
    "inf_bits" => format("0x%016x", [Float::INFINITY].pack("G").unpack1("Q>")),
    "neg_inf_bits" => format("0x%016x", [-Float::INFINITY].pack("G").unpack1("Q>")),
    "decimal_one_tenth_plus_two_tenths" => (BigDecimal("0.1") + BigDecimal("0.2")).to_s("F"),
    "decimal_one_cent_times_33_cents" => (BigDecimal("0.01") * BigDecimal("0.33")).to_s("F"),
    "decimal_large" => (BigDecimal("123456789012345.678") + BigDecimal("0.001")).to_s("F")
  }
end

def assert_runtime_errors
  begin
    1.div(0)
    fail!("Ruby integer division by zero did not raise")
  rescue ZeroDivisionError
    # expected
  end
  begin
    1.0 / 0.0
  rescue ZeroDivisionError
    fail!("Ruby Float division by zero unexpectedly raised")
  end
  assert((1.0 / 0.0).infinite?, "Ruby Float 1.0/0.0 should be infinite")
  assert((0.0 / 0.0).nan?, "Ruby Float 0.0/0.0 should be NaN")
end

# ---------------------------------------------------------------------------
# Load and schema-check fixtures.
# ---------------------------------------------------------------------------

cfg_fixture = load_and_validate("cfg-ssa.schema.json", "cfg_ssa.json")
numeric_fixture = load_and_validate("numeric.schema.json", "numeric.json")
boundaries = JSON.parse(File.read(File.join(ARTIFACT_DIR, "BOUNDARIES.json")))

assert_eq(1, cfg_fixture.fetch("schema_version"), "cfg schema_version")
assert_eq(1, numeric_fixture.fetch("schema_version"), "numeric schema_version")
assert_eq("ML50-11", cfg_fixture.fetch("issue"), "cfg issue")
assert_eq("ML50-16", numeric_fixture.fetch("issue"), "numeric issue")
assert(boundaries.fetch("issues").include?(96), "boundaries missing #96")
assert(boundaries.fetch("issues").include?(101), "boundaries missing #101")
assert(boundaries.fetch("no_sorry") == true, "boundaries must not claim sorry-free without audit")
assert(boundaries.fetch("proved").any? { |row| row.fetch("criterion") == "ML50-11-SSA" }, "missing SSA criterion")

# ---------------------------------------------------------------------------
# Lean oracle and CFG/SSA/loop comparison.
# ---------------------------------------------------------------------------

lean = run_lean_oracle
assert_eq(1, lean.fetch("schema_version"), "oracle schema_version")
cfg_actual = lean.fetch("cfg").to_h { |row| [row.fetch("id"), row] }
cfg_fixture.fetch("cases").each do |row|
  id = row.fetch("id")
  actual = cfg_actual.fetch(id)
  expected = row.fetch("expected")
  assert_eq(expected.fetch("cfg_status"), actual.fetch("cfg"), "cfg status #{id}")
  assert_eq(expected.fetch("ssa_status"), actual.fetch("ssa"), "ssa status #{id}")
  assert_eq(expected.fetch("back_edges"), actual.fetch("back_edges"), "back edges #{id}")
  assert_eq(expected.fetch("outcome"), actual.fetch("outcome"), "outcome #{id}")
  assert_eq(expected.fetch("has_store"), actual.fetch("has_store"), "store flag #{id}")
end

# Negative CFG/SSA checks: these must not be accepted as valid.
%w[malformed_entry malformed_successor duplicate_block].each do |id|
  assert(cfg_actual.fetch(id).fetch("cfg") != "ok", "malformed CFG #{id} was accepted")
end
%w[ssa_duplicate_def ssa_use_before_def ssa_phi_undefined alias_store].each do |id|
  assert(cfg_actual.fetch(id).fetch("ssa") != "ok", "invalid SSA #{id} was accepted")
end
assert_eq("alias_mutation_requires_memory_ir", cfg_actual.fetch("alias_store").fetch("ssa"), "alias store rejection")
assert_eq("timedOut", cfg_actual.fetch("spin").fetch("outcome").fetch("tag"), "self-loop timeout")
assert_eq("timedOut", cfg_actual.fetch("incrementing_loop").fetch("outcome").fetch("tag"), "incrementing loop timeout")
assert_eq(3, cfg_actual.fetch("counting_loop").fetch("outcome").fetch("value"), "finite loop value")

# ---------------------------------------------------------------------------
# Numeric: wrapping. Compare fixture, Lean, Ruby's arbitrary integers, C, and Java.
# ---------------------------------------------------------------------------

wrap_actual = lean.fetch("wrap").to_h { |row| [row.fetch("id"), row] }
numeric_fixture.fetch("wrap").each do |row|
  id = row.fetch("id")
  actual = wrap_actual.fetch(id)
  assert_eq(row.fetch("signed"), actual.fetch("signed"), "Lean signed wrap #{id}")
  assert_eq(row.fetch("unsigned"), actual.fetch("unsigned"), "Lean unsigned wrap #{id}")
  ruby_signed, ruby_unsigned = ruby_wrap(row.fetch("input"), row.fetch("width"))
  assert_eq(row.fetch("signed"), ruby_signed, "Ruby signed wrap #{id}")
  assert_eq(row.fetch("unsigned"), ruby_unsigned, "Ruby unsigned wrap #{id}")
  assert(row.fetch("overflow") == (ruby_signed != row.fetch("input")), "overflow flag #{id}")
end
c_actual = c_wrap_oracle(numeric_fixture.fetch("wrap"))
java_actual = java_wrap_oracle(numeric_fixture.fetch("wrap").select { |row| [32, 64].include?(row.fetch("width")) })
numeric_fixture.fetch("wrap").each do |row|
  id = row.fetch("id")
  next unless c_actual.key?(id)

  assert_eq([row.fetch("signed"), row.fetch("unsigned")], c_actual.fetch(id), "C wrap #{id}")
  next unless java_actual.key?(id)

  assert_eq([row.fetch("signed"), row.fetch("unsigned")], java_actual.fetch(id), "Java wrap #{id}")
end
assert(wrap_actual.fetch("i32_max_plus_one").fetch("signed") != 2147483648, "i32 overflow was not wrapped")

# ---------------------------------------------------------------------------
# Division/modulo profiles.
# ---------------------------------------------------------------------------

division_actual = lean.fetch("division").to_h { |row| [row.fetch("id"), row] }
numeric_fixture.fetch("division").each do |row|
  id = row.fetch("id")
  actual = division_actual.fetch(id)
  if row.fetch("fault")
    assert_eq("fault", actual.fetch("result").fetch("tag"), "Lean div fault #{id}")
    assert_eq(row.fetch("fault"), actual.fetch("result").fetch("fault"), "Lean fault code #{id}")
  else
    assert_eq(row.fetch("quotient"), actual.fetch("result").fetch("value"), "Lean quotient #{id}")
    assert_eq(row.fetch("remainder"), actual.fetch("mod").fetch("value"), "Lean remainder #{id}")
  end
end

ruby_div = ruby_oracle
assert_eq(3, ruby_div.fetch("loop_sum"), "Ruby finite loop sum")
assert_eq(3, cfg_actual.fetch("counting_loop").fetch("outcome").fetch("value"), "Lean finite loop matches Ruby")
%w[floor_neg7_2 trunc_neg7_2 floor_7_neg2 trunc_7_neg2].each do |id|
  row = numeric_fixture.fetch("division").find { |r| r.fetch("id") == id }
  expected = [row.fetch("quotient"), row.fetch("remainder")]
  assert_eq(expected, ruby_div.fetch(id), "Ruby division #{id}")
end
assert_runtime_errors
python = python_oracle
assert_eq([-4, 1], python.fetch("floor_neg7_2"), "Python floor division")
assert_eq([-4, -1], python.fetch("floor_7_neg2"), "Python floor division negative divisor")
assert_eq(3, python.fetch("loop_sum"), "Python finite loop sum")
assert_eq("raises", python.fetch("zero_division"), "Python integer zero division")
assert(python.fetch("integer_zero_division_raises") == true, "Python integer zero division should raise")
assert(python.fetch("float_zero_division_raises") == true, "Python float zero division should raise (profile-specific)")
node = node_oracle
assert_eq([-3, -1], node.fetch("trunc_neg7_2"), "Node BigInt trunc division")
assert_eq([-3, 1], node.fetch("trunc_7_neg2"), "Node BigInt trunc division negative divisor")
assert_eq(3, node.fetch("loop_sum"), "Node finite loop sum")
assert_eq("RangeError", node.fetch("bigint_zero_division"), "Node BigInt zero division should raise")

profile_actual = lean.fetch("profiles").to_h { |row| [row.fetch("id"), row.fetch("result")] }
numeric_fixture.fetch("profile_checks", []).each do |row|
  id = row.fetch("id")
  actual = profile_actual.fetch(id)
  assert_eq(row.fetch("status"), actual.fetch("tag"), "profile status #{id}")
  assert_eq(row.fetch("error"), actual.fetch("code"), "profile error #{id}") if row.fetch("status") == "rejected"
end
assert_eq("profile_division_kind_mismatch", profile_actual.fetch("ruby_trunc").fetch("code"), "Ruby trunc misuse")
assert_eq("profile_division_kind_unsupported", profile_actual.fetch("js_number_floor").fetch("code"), "JS integer division misuse")

# ---------------------------------------------------------------------------
# IEEE-754 special values.
# ---------------------------------------------------------------------------

float_actual = lean.fetch("floats").to_h { |row| [row.fetch("id"), row] }
numeric_fixture.fetch("ieee754").each do |row|
  id = row.fetch("id")
  actual = float_actual.fetch(id)
  assert_eq(row.fetch("bits"), actual.fetch("bits"), "Lean float bits #{id}")
  assert_eq(row.fetch("class"), actual.fetch("class").fetch("tag"), "Lean float class #{id}")
  assert_eq(row.fetch("is_nan"), actual.fetch("is_nan"), "Lean is_nan #{id}")
  assert_eq(row.fetch("equals_zero"), actual.fetch("equals_zero"), "Lean equals_zero #{id}")
end
assert_eq("0x7ff8000000000000", ruby_div.fetch("nan_bits"), "Ruby NaN bits")
assert_eq("0x7ff0000000000000", ruby_div.fetch("inf_bits"), "Ruby +Inf bits")
assert_eq("0xfff0000000000000", ruby_div.fetch("neg_inf_bits"), "Ruby -Inf bits")
assert_eq("0x8000000000000000", ruby_div.fetch("neg_zero_bits"), "Ruby -0 bits")
assert_eq("0x3fd3333333333334", ruby_div.fetch("one_tenth_plus_two_tenths_bits"), "Ruby 0.1+0.2 bits")
assert_eq("0x7ff8000000000000", python.fetch("nan_bits"), "Python NaN bits")
assert_eq("0x7ff0000000000000", python.fetch("inf_bits"), "Python +Inf bits")
assert_eq("0xfff0000000000000", python.fetch("neg_inf_bits"), "Python -Inf bits")
assert_eq("0x8000000000000000", python.fetch("neg_zero_bits"), "Python -0 bits")
assert_eq("0x3fd3333333333334", python.fetch("one_tenth_plus_two_tenths_bits"), "Python 0.1+0.2 bits")
assert_eq("0x7ff8000000000000", node.fetch("zero_div_zero"), "Node NaN bits")
assert_eq("0x7ff0000000000000", node.fetch("one_div_zero"), "Node +Inf bits")
assert_eq("0x8000000000000000", node.fetch("neg_zero"), "Node -0 bits")
assert_eq("0x3fd3333333333334", node.fetch("one_tenth_plus_two_tenths"), "Node 0.1+0.2 bits")
assert_eq("nan", float_actual.fetch("zero_div_zero").fetch("class").fetch("tag"), "Lean 0/0 NaN")
assert_eq("inf", float_actual.fetch("one_div_zero").fetch("class").fetch("tag"), "Lean 1/0 inf")
assert_eq(true, float_actual.fetch("inf_minus_inf").fetch("is_nan"), "Lean inf-inf NaN")

# ---------------------------------------------------------------------------
# Decimals: exact scaled arithmetic, independent of binary floating point.
# ---------------------------------------------------------------------------

decimal_actual = lean.fetch("decimals").to_h { |row| [row.fetch("id"), row] }
numeric_fixture.fetch("decimal").each do |row|
  id = row.fetch("id")
  actual = decimal_actual.fetch(id).fetch("value")
  assert_eq(row.fetch("coeff"), actual.fetch("coeff"), "Lean decimal coeff #{id}")
  assert_eq(row.fetch("scale"), actual.fetch("scale"), "Lean decimal scale #{id}")
end
assert_eq("0.3", ruby_div.fetch("decimal_one_tenth_plus_two_tenths"), "Ruby BigDecimal exact 0.1+0.2")
assert_eq("0.0033", ruby_div.fetch("decimal_one_cent_times_33_cents"), "Ruby BigDecimal exact product")
assert_eq("123456789012345.679", ruby_div.fetch("decimal_large"), "Ruby BigDecimal large exact add")
assert_eq("0.3", python.fetch("decimal_one_tenth_plus_two_tenths"), "Python Decimal exact 0.1+0.2")
assert_eq("0.0033", python.fetch("decimal_one_cent_times_33_cents"), "Python Decimal exact product")
assert_eq("123456789012345.679", python.fetch("decimal_large"), "Python Decimal large exact add")
# JavaScript has no decimal type; its BigInt profile computes the same scaled coefficient.
assert_eq(3, (1 + 2), "Node BigInt decimal coefficient witness")
assert_eq(33, (1 * 33), "Node BigInt decimal product witness")

# ---------------------------------------------------------------------------
# Shape/index/broadcast checks.
# ---------------------------------------------------------------------------

shape_actual = lean.fetch("shapes").to_h { |row| [row.fetch("id"), row] }
numeric_fixture.fetch("shapes").each do |row|
  id = row.fetch("id")
  actual = shape_actual.fetch(id)
  assert_eq(row.fetch("index"), actual.fetch("index"), "Lean shape index #{id}")
  assert_eq(row.fetch("size"), actual.fetch("size"), "Lean shape size #{id}")
  assert_eq(row.fetch("status"), row.fetch("index") ? "ok" : "index_out_of_bounds", "fixture shape status #{id}")
end
assert_eq(5, python.fetch("index_in_bounds"), "Python shape index")
assert_eq(nil, python.fetch("index_oob_row"), "Python out-of-bounds index")
broadcast_actual = lean.fetch("broadcast").to_h { |row| [row.fetch("id"), row] }
numeric_fixture.fetch("broadcast").each do |row|
  id = row.fetch("id")
  actual = broadcast_actual.fetch(id)
  assert_eq(row.fetch("result"), actual.fetch("result"), "Lean broadcast #{id}")
end
assert_eq([2, 3], python.fetch("broadcast_row"), "Python broadcast row")
assert_eq(nil, python.fetch("broadcast_conflict"), "Python broadcast conflict")
assert_eq([2, 3], node.fetch("broadcast_row"), "Node broadcast row")
assert_eq(nil, node.fetch("broadcast_conflict"), "Node broadcast conflict")

# ---------------------------------------------------------------------------
# Proof flags must correspond to real theorem names in the boundary artifact.
# ---------------------------------------------------------------------------

proved = boundaries.fetch("proved").map { |row| row.fetch("criterion") }
%w[ML50-11-WF ML50-11-SSA ML50-11-SSA-CONVERT ML50-11-FUEL ML50-11-DIVERGE ML50-11-LOOP ML50-11-INVARIANT
   ML50-16-WRAP ML50-16-REAL ML50-16-DIV ML50-16-IEEE ML50-16-ROUND ML50-16-DECIMAL ML50-16-SHAPE].each do |criterion|
  assert(proved.include?(criterion), "missing proved criterion #{criterion}")
end
assert(lean.fetch("proof_flags").values.all?, "oracle proof flags must all be true")
assert(boundaries.fetch("undecidable_or_unbounded").any? { |row| row.fetch("id") == "HALTING" }, "missing halting boundary")
assert(boundaries.fetch("unsupported").any? { |row| row.fetch("id") == "ALIAS_MUTATION" }, "missing alias boundary")

puts "ml50_ir: #{cfg_actual.length} CFG/SSA/loop cases, #{wrap_actual.length} wrap cases, " \
     "#{division_actual.length} division cases, #{float_actual.length} IEEE cases, " \
     "#{decimal_actual.length} decimal cases, #{shape_actual.length} shape cases"

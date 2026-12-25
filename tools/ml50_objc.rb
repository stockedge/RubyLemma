# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "tmpdir"
require_relative "../lib/ml50/lean_audit"

module ObjCValue
  module_function

  MIN = -2**63
  MAX = 2**63 - 1
  FIXTURE = "test/fixtures/ml50/objc132/value.m"
  SOURCE = "98345eea3d7de5cb443c7dcb6d5d1b59ebeee545ac1b4751a4cbaacb2b25238c"
  INVALID = [[-1, 0], [3, 0], [0, MIN - 1], [1, MAX + 1], [2, MIN - 1], [2, MAX + 1]].freeze
  CHANGES = [
    ["x + 1;", "x + 0;"], ["return x;", "return 0;"],
    ["[[Premium alloc]", "[[Standard alloc]"], ["if (tag == 1)", "if (tag == 0)"],
    ["++calls;", "calls += 2;"], ["++releases;", "releases += 2;"],
    ["weakRef = owner;", "weakRef = nil;"],
    ["__weak Standard", "__attribute__((objc_precise_lifetime)) __strong Standard"]
  ].freeze

  def capture(*argv, data: "")
    stdout, stderr, status = Open3.capture3(*argv, stdin_data: data)
    raise "failed #{argv.first} #{stderr[0, 300]} #{stdout[0, 150]}" unless status.success? && stderr.empty?

    stdout
  end

  def domain
    rng = Random.new(132)
    values = [MIN, MIN + 1, -2**31 - 1, -2**31, -1, 0, 1, 2**31 - 1, 2**31, MAX - 1, MAX]
    values << rng.rand(MIN..MAX) while values.size < 256
    raise "duplicate sample" unless values.uniq == values

    [0, 1, 2].product(values)
  end

  def oracle(tag, x)
    return "0 0 0 0 1" if tag.zero?

    value = tag == 2 && x < MAX ? x + 1 : x
    "#{value} 1 1 1 1"
  end

  def wire(rows)
    rows.map { |row| row.join(" ") + "\n" }.join
  end

  def native(tmp, source, rows, opt)
    input = File.join(tmp, "value.m")
    exe = File.join(tmp, "value")
    File.binwrite(input, source)
    capture("xcrun", "clang", "-fobjc-arc", "-Wall", "-Wextra", "-Werror", opt,
            input, "-framework", "Foundation", "-o", exe)
    values = capture(exe, data: wire(rows)).lines(chomp: true)
    raise "truncated native execution" unless values.size == rows.size

    values
  end

  def inspect_ast
    dump = capture("xcrun", "clang", "-fobjc-arc", "-fsyntax-only", "-Xclang", "-ast-dump",
                   "-Xclang", "-ast-dump-filter", "-Xclang", "observe", FIXTURE)
    nodes = dump.lines.grep(/ObjCMessageExpr|ObjCPreciseLifetimeAttr|VarDecl.*weakRef/)
    unless nodes.any? { |line| line.include?("selector=value:") && line.include?("NSInteger") } &&
           nodes.any? { |line| line.include?("ObjCPreciseLifetimeAttr") } &&
           nodes.any? { |line| line.include?("weakRef") && line.include?("__weak") }
      raise "missing typed message or ARC lifetime annotations"
    end
    nodes.map { |line| line.gsub(/0x[0-9a-f]+/i, "<address>").strip }
  end

  def verify(tmp, model_only:)
    src = File.read(FIXTURE).gsub("\r\n", "\n")
    raise "unreviewed Objective-C" unless Digest::SHA256.hexdigest(src) == SOURCE

    delta = Integer(src.match(/NSIntegerMax \? x : x \+ (\d+);/)[1])
    check = File.join(tmp, "Check.lean")
    reverse = File.join(tmp, "reverse.m")
    File.binwrite(check, File.read("tools/ml50_objc.lean.in").sub("-- LOWERED", delta.to_s))
    rows = domain
    expected = rows.map { |tag, x| oracle(tag, x) }
    lines = capture("lake", "env", "lean", "--run", check, reverse, data: wire(rows + INVALID)).lines(chomp: true)
    names = %w[source_matches nil_message dispatch_override saturates width_guard no_signed_overflow weak_zeroing no_double_release one_release]
    axioms, statements = ML50::LeanAudit.consume(lines, names, namespace: "ML50.ExtendedIR.ObjC")
    raise "unsafe erasure" unless lines.pop(INVALID.size) == ["invalid"] * INVALID.size
    raise "model mismatch" unless lines == expected

    generated = File.read(reverse).gsub("\r\n", "\n")
    result = { inputs: rows, invalid: INVALID, seed: 132, axioms: axioms, statements: statements,
               lean: lines, reverse: generated, native_status: "unverified", release_eligible: false }
    return result if model_only

    raise "Apple Objective-C runtime required" unless RUBY_PLATFORM.include?("darwin")

    result[:compiler] = capture("xcrun", "clang", "--version")
    result[:sdk] = capture("xcrun", "--show-sdk-version").strip
    result[:ast] = inspect_ast
    result[:observations] = {}
    { source: src, reverse: generated }.each do |name, text|
      %w[-O0 -O2].each do |opt|
        values = native(tmp, text, rows, opt)
        raise "ARC or dispatch mismatch #{name} #{opt}" unless values == expected

        result[:observations]["#{name}#{opt}"] = values
      end
    end
    result[:mutants] = CHANGES.map do |from, to|
      altered = src.sub(from, to)
      values = native(tmp, altered, rows, "-O0")
      i = values.each_index.find { |j| values[j] != expected[j] }
      raise "undetected mutation #{from}" unless i
      raise "unstable witness" unless native(tmp, altered, [rows[i]], "-O2") == [values[i]]

      { change: [from, to], input: rows[i], expected: expected[i], actual: values[i] }
    end
    result.merge(native_status: "observed")
  end
end

if $PROGRAM_NAME == __FILE__
  abort "usage: ruby tools/ml50_objc.rb [--model-only]" unless ARGV.empty? || ARGV == ["--model-only"]
  Dir.mktmpdir("objc132-") { |tmp| puts JSON.generate(ObjCValue.verify(tmp, model_only: !ARGV.empty?)) }
end

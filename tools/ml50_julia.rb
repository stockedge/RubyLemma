# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "tmpdir"
require_relative "../lib/ml50/lean_audit"

module JuliaAmounts
  module_function

  FIXTURE = "test/fixtures/ml50/julia135/amounts.jl"
  SOURCE = "8e60ed50276373466e7fed0cee5ba74f55bd99cec29ca2a990b6a386bd6cecb5"
  MIN = -2**63
  MAX = 2**63 - 1
  INVALID = ["8 1 1 1", "32 -2147483649 1 0", "32 2147483648 1 0",
             "64 #{MIN - 1} 1 0", "64 #{MAX + 1} 1 0", "64 0 1 #{MAX + 1}",
             "64 0 #{MIN - 1} 1", "64 0 1 NaN"].freeze
  CHANGES = [
    ["value - Int64(delta)", "value + Int64(delta)"],
    ["value + delta", "value - delta"],
    ["value + delta", "value + Int64(1)"],
    ["value - Int64(delta)", "value - Int64(1)"],
    ["adjusted[index]", "adjusted[index + 1]"],
    ["adjusted[index]", "adjusted[1]"],
    ["adjusted[index]", "adjusted[end]"],
    ["adjust.(values, delta)", "adjust.(reverse(values), delta)"]
  ].freeze

  def domain
    random = Random.new(135)
    rows = []
    [32, 64].each do |width|
      half = 2**(width - 1)
      [-half, -1, 0, 1, half - 1].product([[], ["M"], [MIN, MAX, "M", 0], [MAX, -1, MIN]]).each do |n, vs|
        [0, 1, 2, 3, 4, 5].each { |i| rows << [width, n, i, *vs] }
      end
      160.times do
        values = Array.new(random.rand(1..7)) { random.rand(4).zero? ? "M" : random.rand(MIN..MAX) }
        rows << [width, random.rand(-half...half), random.rand(1..values.size), *values]
      end
    end
    rows
  end

  def oracle(width, delta, index, *values)
    return "BoundsError" unless index.between?(1, values.length)

    adjusted = values.map do |v|
      next "M" if v == "M"
      sum = width == 32 ? v - delta : v + delta
      sum > MAX ? sum - 2**64 : sum < MIN ? sum + 2**64 : sum
    end
    "#{adjusted.join(',')}|#{adjusted[index - 1]}"
  end

  def wire(rows)
    rows.map { |row| row.join(" ") + "\n" }.join
  end

  def native(tmp, src, rows)
    file = File.join(tmp, "amounts.jl")
    File.binwrite(file, src)
    argv = [ENV.fetch("ML50_JULIA", "julia"), "--startup-file=no", "--history-file=no",
            "--check-bounds=yes", "tools/ml50_julia_native.jl", file]
    out, err, status = Open3.capture3(*argv, stdin_data: wire(rows))
    raise "Julia failed #{err[0, 300]}" unless status.success? && err.empty?
    lines = out.lines(chomp: true)
    typed = lines.shift(4)
    expected = ["Int64", "Missing"].product(%w[Int32 Int64])
    raise "wrong typed IR" unless typed.size == 4 && typed.zip(expected).all? do |line, (v, d)|
      line.match?(/\AIR #{v} #{d} [1-9]\d* #{v} [1-9]\d*\z/)
    end
    raise "truncated output" unless lines.size == rows.size
    [typed, lines]
  end

  def verify(tmp, model_only:)
    source = File.read(FIXTURE).gsub("\r\n", "\n")
    raise "unreviewed Julia module" unless Digest::SHA256.hexdigest(source) == SOURCE
    width = Integer(source.match(/delta::Int(\d+)\) = value -/)[1])
    rows = domain
    check, output = %w[Check.lean reverse.jl].map { |s| File.join(tmp, s) }
    File.binwrite(check, File.read("tools/ml50_julia.lean.in").sub("-- LOWERED", width.to_s))
    out, err, status = Open3.capture3("lake", "env", "lean", "--run", check, output,
                                     stdin_data: wire(rows) + INVALID.join("\n") + "\n")
    raise "Lean failure #{err} #{out[0, 200]}" unless status.success? && err.empty?
    lines = out.lines(chomp: true)
    names = %w[source_matches wrap_range wrap_preserves wrap_edges missing_propagates dispatch_distinct broadcast_length one_based lookup_broadcast]
    axioms, statements = ML50::LeanAudit.consume(lines, names, namespace: "ML50.ExtendedIR.Julia")
    raise "unsafe erasure" unless lines.pop(INVALID.size) == ["invalid"] * INVALID.size
    raise "model mismatch" unless lines == rows.map { |r| oracle(*r) }
    reverse = File.read(output).gsub("\r\n", "\n")
    result = { seed: 135, lean: lines, inputs: rows, invalid: INVALID, axioms: axioms,
               statements: statements, reverse: reverse, native_status: "unverified", release_eligible: false }
    return result if model_only

    result[:typed], result[:source] = native(tmp, source, rows)
    result[:reverse_typed], result[:regenerated] = native(tmp, reverse, rows)
    raise "native mismatch" unless result[:source] == lines && result[:regenerated] == lines
    result[:mutants] = CHANGES.map do |a, b|
      variant = source.sub(a, b)
      _, actual = native(tmp, variant, rows)
      i = actual.each_index.find { |j| actual[j] != lines[j] }
      raise "surviving mutation" unless i
      raise "unstable witness" unless native(tmp, variant, [rows[i]]).last == [actual[i]]
      { change: [a, b], input: rows[i], expected: lines[i], actual: actual[i] }
    end
    result.merge(native_status: "observed")
  end
end

if $PROGRAM_NAME == __FILE__
  abort "usage: ruby tools/ml50_julia.rb [--model-only]" unless ARGV.empty? || ARGV == ["--model-only"]
  Dir.mktmpdir { |dir| puts JSON.generate(JuliaAmounts.verify(dir, model_only: !ARGV.empty?)) }
end

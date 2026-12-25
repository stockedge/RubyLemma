# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "tmpdir"
require_relative "../lib/ml50/lean_audit"

module OCamlApproval
  module_function

  MIN = -2**62
  MAX = 2**62 - 1
  FIXTURE = "test/fixtures/ml50/ocaml138/policy.ml"
  SOURCE = "3a0b5953752710d2083544f791b9a2a69394faf1d886ca798692419f6a5f03eb"
  INVALID = ["M #{MIN - 1}", "D #{MAX + 1}", "X 1", "M", "A 1", "D 1.5"].freeze
  CHANGES = [
    ["n + 5", "n - 5"], ["n < 0", "n <= 0"], ["fee > 500", "fee >= 500"],
    ["Denied 3", "Denied 4"], ["mark 2;", "mark 8;"], ["mark 5;", "mark 6;"],
    ["mark 4;", "mark 3;"], ["fee < 0 || fee > 500", "fee > 500"]
  ].freeze

  def domain
    rng = Random.new(138)
    ns = [MIN, MIN + 1, -5, -1, 0, 1, 494, 495, 496, 500, MAX - 5, MAX - 4, MAX]
    ns << rng.rand(MIN..MAX) while ns.size < 256
    ["A"] + %w[M D].product(ns).map { |tag, n| "#{tag} #{n}" }
  end

  def oracle(row)
    return "3 0 15" if row == "A"

    tag, raw = row.split
    n = Integer(raw)
    return "7 0 125" if n.negative?

    fee = n + 5
    fee -= 2**63 if fee > MAX
    return "0 #{fee} 124" if tag == "D"

    fee.between?(0, 500) ? "0 #{fee} 123" : "9 0 1235"
  end

  def native(src, rows, compiler)
    driver = File.expand_path("adapters/ml50/ocaml/driver.ml")
    Dir.mktmpdir("ocaml-") do |dir|
      File.binwrite(File.join(dir, "policy.ml"), src)
      File.binwrite(File.join(dir, "driver.ml"), File.binread(driver))
      ver, err, status = Open3.capture3(compiler, "-version")
      raise "requires OCaml 5.3.0" unless status.success? && err.empty? && ver.strip == "5.3.0"

      _, typed, status = Open3.capture3(compiler, "-dtypedtree", "-c", "policy.ml", chdir: dir)
      unless status.success? && !typed.include?("Warning ") &&
             %w[Texp_match Texp_try Texp_sequence Texp_apply Tpat_construct].all? { |name| typed.include?(name) }
        raise "incomplete typedtree"
      end
      object = compiler == "ocamlc" ? "policy.cmo" : "policy.cmx"
      _, log, status = Open3.capture3(compiler, "-o", "check", object, "driver.ml", chdir: dir)
      raise "link failure" unless status.success? && log.empty?
      raw, errors, status = Open3.capture3(File.join(dir, "check"), chdir: dir, stdin_data: rows.join("\n") + "\n")
      values = raw.lines(chomp: true)
      raise "runtime failure" unless status.success? && errors.empty? && values.size == rows.size
      [typed, values]
    end
  end

  def verify(tmp, model_only:)
    src = File.read(FIXTURE).gsub("\r\n", "\n")
    raise "unreviewed source" unless Digest::SHA256.hexdigest(src) == SOURCE
    fee = Integer(src.match(/n \+ (\d+)/)[1])
    cap = Integer(src.match(/fee > (\d+)/)[1])
    nodes = src.lines.each_with_index.filter_map do |s, i|
      next if s.strip.empty?
      { text: s.strip, span: [i + 1, s.index(s.strip) + 1, s.chomp.size] }
    end
    rows = domain
    check, file = %w[Check.lean reverse.ml].map { |s| File.join(tmp, s) }
    File.binwrite(check, File.read("tools/ml50_ocaml.lean.in").sub("-- LOWERED", "⟨#{fee},#{cap}⟩"))
    out, err, status = Open3.capture3("lake", "env", "lean", "--run", check, file,
                                     stdin_data: (rows + INVALID).join("\n") + "\n")
    raise "Lean failed #{err} #{out[0, 250]}" unless status.success? && err.empty?
    lines = out.lines(chomp: true)
    names = %w[source_matches machine_range charge_wrap anonymous_trace negative_stops admin_trace member_trace cap_reorder]
    axioms, statements = ML50::LeanAudit.consume(lines, names, namespace: "ML50.ExtendedIR.OCaml")
    raise "invalid input accepted" unless lines.pop(INVALID.size) == ["invalid"] * INVALID.size
    raise "model mismatch" unless lines == rows.map { |row| oracle(row) }
    reverse = File.read(file).gsub("\r\n", "\n")
    result = { inputs: rows, seed: 138, invalid: INVALID, lean: lines, reverse: reverse,
               ir: { nodes: nodes, fee: fee, cap: cap, int_size: 63 }, axioms: axioms,
               statements: statements, native_status: "unverified", release_eligible: false }
    return result if model_only

    result[:observations] = {}
    %w[ocamlc ocamlopt].each do |compiler|
      { source: src, reverse: reverse }.each do |key, text|
        typed, values = native(text, rows, compiler)
        raise "native mismatch" unless values == lines
        result[:observations]["#{compiler}_#{key}"] = { typedtree: typed, values: values }
      end
    end
    result[:mutants] = CHANGES.map do |a, b|
      variant = src.sub(a, b)
      _, actual = native(variant, rows, "ocamlc")
      i = actual.each_index.find { |j| actual[j] != lines[j] }
      raise "surviving mutation" unless i
      raise "unstable witness" unless native(variant, [rows[i]], "ocamlopt").last == [actual[i]]
      { change: [a, b], input: rows[i], expected: lines[i], actual: actual[i] }
    end
    result.merge(native_status: "observed")
  end
end

if $PROGRAM_NAME == __FILE__
  abort "usage: ruby tools/ml50_ocaml.rb [--model-only]" unless ARGV.empty? || ARGV == ["--model-only"]
  Dir.mktmpdir { |dir| puts JSON.generate(OCamlApproval.verify(dir, model_only: !ARGV.empty?)) }
end

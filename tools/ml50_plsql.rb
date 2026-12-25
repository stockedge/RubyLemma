# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "tmpdir"
require_relative "../lib/ml50/lean_audit"

module PLSQLApproval
  module_function

  FIXTURE = "test/fixtures/ml50/plsql136/approve.sql"
  SOURCE = "19a663ecc5f118d5549b1bca01c1f59b2d058fd30fa1765fcbc5c1e69831b68f"
  REVERSE = "e734ac6595af7f065c37743e0d6123563e814c481676f3ebf65a972a9bb1c475"
  ACTORS = { "N" => "null", "E" => "''", "A" => "'A'", "S" => "' '" }.freeze
  INVALID = ["1000000 A 1", "-1000000 E 1", "1 X 1", "1 A 0.5", "0 S 1000000000", "1 N -1000000000"].freeze
  CHANGES = [
    ["p_actor is null", "p_actor is not null"], ["round(", "trunc("],
    ["number(5,2)", "number(6,2)"], ["v_amount <= 0", "v_amount < 0"],
    ["v_amount > 500", "v_amount >= 500"], ["v_amount * 100", "v_amount * 10"],
    ["when denied then\n    rollback to before_approval;", "when denied then\n    null;"],
    ["when value_error then\n    rollback to before_approval;", "when value_error then\n    null;"]
  ].freeze

  def domain
    edges = ["N", -999999999, -999995, -999994, -5, -4, 0, 4, 5, 14, 15, 499995,
             500000, 500004, 500005, 999994, 999995, 999999999]
    rows = [-999999, 0, 999999].product(ACTORS.keys, edges)
    rng = Random.new(136)
    512.times do
      rows << [rng.rand(-999999..999999), %w[A S].sample(random: rng), rng.rand(-1200000..1200000)]
    end
    rows
  end

  def oracle(caller, actor, mills)
    return "denied #{caller} _" if %w[N E].include?(actor) || mills == "N"

    magnitude = (mills.abs + 5) / 10
    return "overflow #{caller} _" if magnitude > 99999
    return "denied #{caller} _" unless mills.positive? && magnitude.between?(1, 50000)

    "approved #{caller} #{magnitude}"
  end

  def lower(source)
    raise "unreviewed procedure" unless Digest::SHA256.hexdigest(source) == SOURCE
    nodes = source.lines.each_with_index.filter_map do |line, i|
      next if line.strip.empty?
      { text: line.strip, span: [i + 1, line.index(line.strip) + 1, line.chomp.size] }
    end
    { nodes: nodes, amount: source.match(/v_amount number\((\d+),(\d+)\)/).captures.map(&:to_i),
      cap: source.match(/v_amount > (\d+)/)[1].to_i,
      savepoint: source.match(/savepoint (\w+);/)[1] }
  end

  def script(source, rows)
    calls = rows.map do |caller, actor, mills|
      raise "invalid caller" unless caller.is_a?(Integer) && caller.abs <= 999999
      raise "invalid mills" unless mills == "N" || (mills.is_a?(Integer) && mills.abs <= 999999999)

      "  run_one(#{caller}, #{ACTORS.fetch(actor)}, #{mills == 'N' ? 'null' : mills});"
    end
    File.read("adapters/ml50/plsql/replay.sql").sub("-- PROCEDURE") { source }.sub("-- CASES") { calls.join("\n") }
  end

  def native(source, rows)
    alias_name = ENV.fetch("ML50_ORACLE_TEST_ALIAS", "")
    raise "Oracle 19c test wallet alias required" unless alias_name.match?(/\A[A-Za-z][A-Za-z0-9_]{0,63}\z/)
    exe = ENV.fetch("ML50_SQLPLUS", "sqlplus")
    Dir.mktmpdir("ml50-oracle-") do |dir|
      File.binwrite(File.join(dir, "replay.sql"), script(source, rows))
      path = File.join(dir, "result.txt")
      pid = Process.spawn(exe, "-L", "-S", "/@#{alias_name}", "@replay.sql", chdir: dir,
                          in: File::NULL, out: path, err: [:child, :out])
      deadline = Process.clock_gettime(Process::CLOCK_MONOTONIC) + 120
      loop do
        done = Process.wait2(pid, Process::WNOHANG)
        raise "Oracle batch failed" if done && !done.last.success?
        break if done
        if Process.clock_gettime(Process::CLOCK_MONOTONIC) >= deadline
          Process.kill("KILL", pid)
          Process.wait(pid)
          raise "Oracle timeout"
        end
        sleep 0.2
      end
      lines = File.readlines(path).map(&:strip).reject(&:empty?)
      unless lines.size == rows.size && lines.all? { |s| s.match?(/\A(?:approved|overflow|denied) -?\d+ (?:_|-?\d+)\z/) }
        raise "invalid SQL*Plus output"
      end
      lines
    end
  end

  def verify(tmp, model_only:)
    source = File.read(FIXTURE).gsub("\r\n", "\n")
    ir = lower(source)
    rows = domain
    data = rows.map { |r| r.join(" ") } + INVALID
    check = File.join(tmp, "Check.lean")
    output = File.join(tmp, "reverse.sql")
    File.binwrite(check, File.read("tools/ml50_plsql.lean.in").sub("-- LOWERED", ir[:cap].to_s))
    out, err, status = Open3.capture3("lake", "env", "lean", "--run", check, output,
                                     stdin_data: data.join("\n") + "\n")
    raise "Lean failed #{err} #{out[0, 200]}" unless status.success? && err.empty?
    lines = out.lines(chomp: true)
    names = %w[source_matches empty_is_null null_before_conversion rounding_bound ties_away number_overflow caller_preserved rollback approved_range]
    axioms, statements = ML50::LeanAudit.consume(lines, names, namespace: "ML50.ExtendedIR.PLSQL")
    raise "unsafe conversion" unless lines.pop(INVALID.size) == ["invalid"] * INVALID.size
    raise "model mismatch" unless lines == rows.map { |row| oracle(*row) }
    reverse = File.read(output).gsub("\r\n", "\n")
    raise "unexpected regeneration" unless Digest::SHA256.hexdigest(reverse) == REVERSE

    result = { inputs: rows, seed: 136, invalid: INVALID, ir: ir, lean: lines, reverse: reverse,
               axioms: axioms, statements: statements, native_status: "blocked", release_eligible: false }
    return result if model_only
    result[:source] = native(source, rows)
    result[:regenerated] = native(reverse, rows)
    raise "Oracle mismatch" unless result[:source] == lines && result[:regenerated] == lines
    result[:mutants] = CHANGES.map do |a, b|
      variant = source.sub(a, b)
      actual = native(variant, rows)
      i = actual.each_index.find { |j| actual[j] != lines[j] }
      raise "surviving mutation" unless i
      raise "unstable witness" unless native(variant, [rows[i]]) == [actual[i]]
      { change: [a, b], input: rows[i], expected: lines[i], actual: actual[i] }
    end
    result.merge(native_status: "observed")
  end
end

if $PROGRAM_NAME == __FILE__
  abort "usage: ruby tools/ml50_plsql.rb [--model-only]" unless ARGV.empty? || ARGV == ["--model-only"]
  Dir.mktmpdir { |dir| puts JSON.generate(PLSQLApproval.verify(dir, model_only: !ARGV.empty?)) }
end

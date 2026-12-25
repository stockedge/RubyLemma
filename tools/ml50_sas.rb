# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "tmpdir"
require_relative "../lib/ml50/lean_audit"

module SASGroups
  module_function

  FIXTURE = "test/fixtures/ml50/sas133/groups.sas"
  SOURCE = "8b12b084fe99ca91493a1c8c01e5c47c3fff3a260a4eb158550bbcd7ba238182"
  REVERSE = "766748a0fb5cfb3eb7b4b224cc9bcc0c479b978955f5db47ae6579b2b9decc5a"
  MISSING = ["._", ".", *("A".."Z").map { |v| ".#{v}" }].freeze
  LIMIT = 2**53
  INVALID = ["2 0\n1 1", "1 .AA", "1 1.5", "1 #{LIMIT + 1}", "1 #{LIMIT}\n1 2", "1 -#{LIMIT}\n1 -2"].freeze
  CHANGES = [
    ["first.grp then", "last.grp then"], ["balance = 0;", "balance = 1;"],
    ["rank = 0;", "rank = 1;"], ["amount > codes", "amount >= codes"],
    ["absent + 1", "absent + 2"], ["balance + amount", "balance - amount"],
    ["begin_flag = first.grp", "begin_flag = last.grp"], ["end_flag = last.grp", "end_flag = first.grp"]
  ].freeze

  def lower(source)
    nodes = source.lines.each_with_index.filter_map do |line, i|
      statement = line.strip
      next if statement.empty?
      raise "unsupported multi-line statement" unless statement.end_with?(";")

      { op: statement.split.first, text: statement, span: [i + 1, line.index(statement) + 1, line.chomp.size] }
    end
    raise "unreviewed SAS DATA step" unless Digest::SHA256.hexdigest(source) == SOURCE
    decl = source.match(/codes\[(\d+)\] _temporary_ \(([^)]+)\)/)
    raise "invalid missing order" unless decl && decl[2].split == MISSING

    { nodes: nodes, count: Integer(decl[1]), retained: %w[balance absent], by: "grp", numeric_bytes: 8 }
  end

  def domain
    groups = [MISSING, [LIMIT, 1, -1], [-LIMIT, -1, 1], [1], [2, ".", 3, ".Z"], [-4, "._"]]
    rng = Random.new(133)
    128.times do
      groups << Array.new(rng.rand(1..9)) do
        rng.rand(3).zero? ? MISSING.sample(random: rng) : rng.rand(-10000..10000)
      end
    end
    groups.each_with_index.flat_map { |values, i| values.map { |v| [i + 1, v] } }
  end

  def oracle(rows)
    raise "empty domain" if rows.empty?
    previous = nil
    balance = 0.0
    absent = 0
    rows.each_with_index.map do |(group, value), i|
      raise "unsorted group" if previous && group < previous
      first = group != previous
      last = rows.dig(i + 1, 0) != group
      balance, absent = 0.0, 0 if first
      rank = MISSING.index(value)
      if rank
        absent += 1
      else
        raise "unsupported precision" unless value.is_a?(Integer) && value.abs <= LIMIT &&
                                             (balance.to_i + value).abs <= LIMIT + 1
        balance += value.to_f
      end
      previous = group
      [group, rank || 28, balance.to_i, absent, first ? 1 : 0, last ? 1 : 0].join(" ")
    end
  end

  def wire(rows)
    rows.map { |pair| pair.join(" ") + "\n" }.join
  end

  def model(tmp, ir, rows)
    check = File.join(tmp, "Check.lean")
    reverse = File.join(tmp, "reverse.sas")
    File.binwrite(check, File.read("tools/ml50_sas.lean.in").sub("-- LOWERED", ir[:count].to_s))
    command = ["lake", "env", "lean", "--run", check, reverse]
    out, err, status = Open3.capture3(*command, stdin_data: wire(rows))
    raise "Lean failure #{err} #{out[0, 300]}" unless status.success? && err.empty?

    lines = out.lines(chomp: true)
    names = %w[source_matches all_missing_first missing_order group_reset retain_missing retain_numeric ties unsupported singleton within_group unsorted_rejected]
    axioms, statements = ML50::LeanAudit.consume(lines, names, namespace: "ML50.ExtendedIR.SAS")
    raise "PDV mismatch" unless lines == oracle(rows)

    generated = File.read(reverse).gsub("\r\n", "\n")
    raise "regeneration mismatch" unless Digest::SHA256.hexdigest(generated) == REVERSE

    INVALID.each do |data|
      _, diagnostic, rc = Open3.capture3(*command, stdin_data: data + "\n")
      unless rc.exitstatus == 1 && diagnostic.match?(/uncaught exception: (amount|unsupported group or precision)/)
        raise "guard did not reject #{data.inspect}: #{diagnostic}"
      end
    end
    { lean: lines, reverse: generated, axioms: axioms, statements: statements }
  end

  def native(exe, src, rows)
    Dir.mktmpdir("sas133-") do |dir|
      File.binwrite(File.join(dir, "input.txt"), wire(rows))
      File.binwrite(File.join(dir, "groups.sas"), "%put ML50_VERSION=&sysvlong4;\n" + src)
      pid = Process.spawn(exe, "-sysin", "groups.sas", "-log", "run.log", "-noterminal", "-nosplash",
                          chdir: dir, out: File::NULL, err: File::NULL)
      deadline = Process.clock_gettime(Process::CLOCK_MONOTONIC) + 120
      loop do
        done = Process.wait2(pid, Process::WNOHANG)
        raise "SAS failed" if done && !done.last.success?
        break if done
        if Process.clock_gettime(Process::CLOCK_MONOTONIC) >= deadline
          Process.kill("KILL", pid)
          Process.wait(pid)
          raise "SAS timed out"
        end
        sleep 0.1
      end
      log = File.binread(File.join(dir, "run.log"))
      raise "missing SAS 9.4 log or runtime error" unless log.match?(/^ML50_VERSION=9\.04/) &&
        !log.match?(/^(ERROR|WARNING)\b|Invalid data for|uninitialized/i)
      outputs = File.readlines(File.join(dir, "output.txt")).map { |line| line.split.join(" ") }
      raise "incomplete SAS output" unless outputs.size == rows.size

      outputs
    end
  end

  def verify(model_only:)
    src = File.read(FIXTURE).gsub("\r\n", "\n")
    ir = lower(src)
    rows = domain
    result = Dir.mktmpdir { |dir| model(dir, ir, rows) }
    result.merge!(seed: 133, inputs: rows, ir: ir, invalid: INVALID, native_status: "blocked", release_eligible: false)
    return result if model_only

    exe = ENV.fetch("ML50_SAS_EXE", "")
    raise "licensed SAS 9.4 required" unless File.file?(exe) && File.executable?(exe)
    exe = File.expand_path(exe)
    result[:source] = native(exe, src, rows)
    result[:regenerated] = native(exe, result[:reverse], rows)
    raise "native mismatch" unless result[:source] == result[:lean] && result[:regenerated] == result[:lean]
    result[:mutants] = CHANGES.map do |a, b|
      variant = src.sub(a, b)
      actual = native(exe, variant, rows)
      i = actual.each_index.find { |j| actual[j] != result[:lean][j] }
      raise "surviving mutation" unless i
      witness = rows.select { |g, _| g == rows[i][0] }
      expected = result[:lean].slice(rows.index(witness.first), witness.size)
      replay = native(exe, variant, witness)
      raise "counterexample not reproduced" unless replay == actual.slice(rows.index(witness.first), witness.size) && replay != expected
      { change: [a, b], input: witness, expected: expected, actual: replay }
    end
    result.merge(native_status: "observed")
  end
end

if $PROGRAM_NAME == __FILE__
  abort "usage: ruby tools/ml50_sas.rb [--model-only]" unless ARGV.empty? || ARGV == ["--model-only"]
  puts JSON.generate(SASGroups.verify(model_only: !ARGV.empty?))
end

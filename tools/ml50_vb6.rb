# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "tmpdir"
require_relative "../lib/ml50/lean_audit"

module VB6Approval
  module_function

  ROOT = File.expand_path("..", __dir__)
  FIXTURE = "test/fixtures/ml50/vb6131/Fee.bas"
  SOURCE = "b1d229f51e8542759905a92ff4182e53de0e1aa006d955c380ff2748a5af78d9"
  REVERSE = "6092fab7a551e46581edd026f14f8f15f84df9bc6b079bba97ac0e6bb0265213"
  MIN = -2**31
  MAX = 2**31 - 1
  INVALID = [[MIN - 1, 0, 0], [MAX + 1, 0, 0], [0, -32769, 0], [0, 32768, 0],
             [0, 0, MIN - 1], [0, 0, MAX + 1]].freeze
  CHANGES = [
    ["attempts + 1&", "attempts + 2&"], ["ByRef attempts", "ByVal attempts"],
    ["ByRef total", "ByVal total"], ["94&", "93&"], ["units = 0", "units = 1"],
    ["units < 0", "units <= 0"], ["25&", "26&"], ["Charge = Err.Number", "Charge = 99&"]
  ].freeze

  def read(path)
    File.binread(File.join(ROOT, path)).gsub("\r\n", "\n").force_encoding("UTF-8")
  end

  def domain
    values = ["N", "E", "X", MIN, -32769, -32768, -32767, -1, 0, 1, 24, 25, 26,
              32741, 32742, 32743, 32766, 32767, 32768, MAX]
    values.product([-32768, -1, 0, 1, 32767], [MIN, -1, 0, 1, MAX - 1, MAX]).shuffle(random: Random.new(131))
  end

  def oracle(raw, total, attempts)
    return "6 #{total} #{attempts}" if attempts == MAX

    n = raw == "E" ? 0 : raw
    code = case n
           when "N" then 94
           when "X" then 13
           when -32768..-1 then 5
           when 0..32742 then 0
           else 6
           end
    "#{code} #{code.zero? ? n + 25 : total} #{attempts + 1}"
  end

  def lower(src)
    nodes = src.lines.each_with_index.filter_map do |line, i|
      text = line.strip
      next if text.empty? || text.start_with?("Attribute ", "Option ")

      { text: text, span: [i + 1, line.index(text) + 1, line.chomp.size] }
    end
    raise "unreviewed VB6 module" unless Digest::SHA256.hexdigest(src) == SOURCE

    fee = Integer(src.match(/CLng\(units\) \+ (\d+)&/)[1])
    { profile: "vb6-fee/1", nodes: nodes, fee: fee, widths: [16, 32], byref: %w[total attempts] }
  end

  def wire(rows)
    rows.map { |row| row.join(" ") + "\n" }.join
  end

  def model(tmp, rows, ir)
    check = File.join(tmp, "Check.lean")
    reverse = File.join(tmp, "Fee.bas")
    File.write(check, read("tools/ml50_vb6.lean.in").sub("-- LOWERED", ir.fetch(:fee).to_s), mode: "wb")
    out, err, status = Open3.capture3("lake", "env", "lean", "--run", check, reverse,
                                     stdin_data: wire(rows + INVALID), chdir: ROOT)
    raise "Lean failed #{err} #{out[0, 400]}" unless status.success? && err.empty?

    lines = out.lines(chomp: true)
    names = %w[source_matches counter_first null_empty type_mismatch integer_boundaries failed_write wire_guard]
    axioms, statements = ML50::LeanAudit.consume(lines, names, namespace: "ML50.ExtendedIR.VB6")
    raise "unsafe width erasure" unless lines.pop(INVALID.size) == ["invalid"] * INVALID.size
    raise "model mismatch" unless lines == rows.map { |row| oracle(*row) }

    generated = File.binread(reverse).gsub("\r\n", "\n")
    raise "unexpected emitted module" unless Digest::SHA256.hexdigest(generated) == REVERSE

    { axioms: axioms, statements: statements, reverse: generated, lean: lines }
  end

  def execute(tmp, *args)
    pid = Process.spawn(*args, chdir: tmp, out: File::NULL, err: File::NULL)
    deadline = Process.clock_gettime(Process::CLOCK_MONOTONIC) + 60
    loop do
      finished = Process.wait2(pid, Process::WNOHANG)
      return finished.last.success? if finished
      if Process.clock_gettime(Process::CLOCK_MONOTONIC) >= deadline
        Process.kill("KILL", pid)
        Process.wait(pid)
        raise "VB6 process timed out"
      end
      sleep 0.1
    end
  end

  def native(compiler, source, rows)
    Dir.mktmpdir("vb6-") do |tmp|
      files = { "Fee.bas" => source, "Main.bas" => read("adapters/ml50/vb6/Main.bas"),
                "Approval.vbp" => read("adapters/ml50/vb6/Approval.vbp"), "input.txt" => wire(rows) }
      files.each { |name, text| File.binwrite(File.join(tmp, name), text.gsub("\n", "\r\n")) }
      exe = File.join(tmp, "Approval.exe")
      log = File.join(tmp, "build.log")
      ok = execute(tmp, compiler, "/make", File.join(tmp, "Approval.vbp"), "/out", log)
      raise "VB6 compilation failed" unless ok && File.file?(exe) && File.file?(log)
      raise "VB6 execution failed" unless execute(tmp, exe)

      lines = File.readlines(File.join(tmp, "output.txt"), chomp: true)
      raise "truncated VB6 output" unless lines.size == rows.size

      lines
    end
  end

  def verify(model_only:)
    src = read(FIXTURE)
    ir = lower(src)
    rows = domain
    result = Dir.mktmpdir("vb6-lean-") { |tmp| model(tmp, rows, ir) }
    result.merge!(ir: ir, inputs: rows, invalid: INVALID, seed: 131, native_status: "unverified", release_eligible: false)
    return result if model_only

    compiler = ENV["ML50_VB6_EXE"].to_s
    unless Gem.win_platform? && File.basename(compiler).casecmp?("vb6.exe") && File.file?(compiler)
      raise "licensed VB6 compiler required (ML50_VB6_EXE)"
    end
    compiler = File.expand_path(compiler)
    result[:source] = native(compiler, src, rows)
    result[:regenerated] = native(compiler, result[:reverse], rows)
    raise "native mismatch" unless result[:source] == result[:lean] && result[:regenerated] == result[:lean]

    result[:mutants] = CHANGES.map do |from, to|
      changed = src.sub(from, to)
      values = native(compiler, changed, rows)
      i = values.each_index.find { |j| values[j] != result[:lean][j] }
      raise "undetected mutation #{from}" unless i
      raise "unstable result" unless native(compiler, changed, [rows[i]]) == [values[i]]

      { change: [from, to], input: rows[i], expected: result[:lean][i], actual: values[i] }
    end
    result.merge(native_status: "observed", compiler_sha256: Digest::SHA256.file(compiler).hexdigest)
  end
end

if $PROGRAM_NAME == __FILE__
  abort "usage: ruby tools/ml50_vb6.rb [--model-only]" unless ARGV.empty? || ARGV == ["--model-only"]
  puts JSON.generate(VB6Approval.verify(model_only: ARGV == ["--model-only"]))
end

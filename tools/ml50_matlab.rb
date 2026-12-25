# frozen_string_literal: true

require "digest"
require "json"
require "open3"
require "tmpdir"
require_relative "../lib/ml50/lean_audit"

module MatlabAggregate
  module_function

  FIXTURE = "test/fixtures/ml50/matlab134/aggregate.m"
  SOURCE = "b15c83b92f1e9f4d464fbd27cf6e8043956a600010001a60056e016f2550b64c"
  INVALID = ["1 1001", "2 -1001", "3 Inf", "1 0.5", "9007199254740993 1", "NaN 1"].map { |s| s + " 1" * 7 }.freeze
  CHANGES = [
    ["k < 1", "k <= 1"], ["k > numel", "k >= numel"],
    ["A * B", "A .* B"], ["A .* B", "A * B"], ["A * B", "B * A"],
    ["C(k)", "C(1)"], ["D(k)", "D(4)"], ["sum(C(:))", "sum(C(:), 'omitnan')"]
  ].freeze

  def domain
    rng = Random.new(134)
    basic = [1, 2, 3, 4] * 2
    samples = [basic, [1000] * 8, [-1000, 1000] * 4, [0] * 8]
    8.times { |i| samples << basic.dup.tap { |m| m[i] = "NaN" } }
    116.times { samples << Array.new(8) { rng.rand(-1000..1000) } }
    samples.flat_map { |cells| [-1, 0, 1, 2, 3, 4, 5].map { |k| [k, *cells] } }
  end

  def oracle(row)
    k, *values = row
    return "bounds" unless (1..4).cover?(k)
    a, b = values.map { |v| v == "NaN" ? Float::NAN : v.to_f }.each_slice(4).to_a
    c = Array.new(4) do |i|
      r = i % 2
      j = i / 2
      2.times.sum { |p| a[r + 2 * p] * b[p + 2 * j] }
    end
    d = a.zip(b).map { |x, y| x * y }
    [c[k - 1], d[k - 1], c.sum, d.sum].map { |v| v.nan? ? "NaN" : v.to_i.to_s }.join(" ")
  end

  def wire(rows)
    rows.map { |r| r.join(" ") + "\n" }.join
  end

  def native(exe, source, rows)
    Dir.mktmpdir("matlab134-") do |dir|
      File.binwrite(File.join(dir, "aggregate.m"), source)
      File.binwrite(File.join(dir, "input.txt"), wire(rows))
      File.binwrite(File.join(dir, "driver.m"), <<~MATLAB)
        assert(strcmp(version('-release'),'2025b'))
        values = readmatrix('input.txt','Delimiter',' ','FileType','text');
        out = fopen('output.txt','wt');
        for i = 1:size(values,1)
          a = reshape(values(i,2:5),2,2);
          b = reshape(values(i,6:9),2,2);
          result = aggregate(a,b,values(i,1));
          fprintf(out,'%s\\n',char(join(result," ")));
        end
        fclose(out);
      MATLAB
      pid = Process.spawn(exe, "-sd", dir, "-batch", "driver", chdir: dir,
                          out: File.join(dir, "run.log"), err: [:child, :out])
      deadline = Process.clock_gettime(Process::CLOCK_MONOTONIC) + 240
      loop do
        done = Process.wait2(pid, Process::WNOHANG)
        raise "MATLAB batch failure" if done && !done.last.success?
        break if done
        if Process.clock_gettime(Process::CLOCK_MONOTONIC) >= deadline
          Process.kill("KILL", pid)
          Process.wait(pid)
          raise "MATLAB timeout"
        end
        sleep 0.2
      end
      result = File.readlines(File.join(dir, "output.txt"), chomp: true).map do |line|
        line.split.map { |s| s == "-0" ? "0" : s }.join(" ")
      end
      raise "incomplete MATLAB output" unless result.size == rows.size
      result
    end
  end

  def verify(tmp, model_only:)
    source = File.read(FIXTURE).gsub("\r\n", "\n")
    raise "unreviewed MATLAB source" unless Digest::SHA256.hexdigest(source) == SOURCE
    nodes = source.lines.each_with_index.map do |line, i|
      { text: line.strip, span: [i + 1, line.index(line.strip) + 1, line.chomp.size] }
    end
    ir = { nodes: nodes, shape: [2, 2], storage: "column-major", type: "double" }
    rows = domain
    check = File.join(tmp, "Check.lean")
    output = File.join(tmp, "reverse.m")
    File.binwrite(check, File.read("tools/ml50_matlab.lean.in").sub("-- LOWERED", ir[:shape].reduce(:*).to_s))
    out, err, status = Open3.capture3("lake", "env", "lean", "--run", check, output,
                                     stdin_data: wire(rows) + INVALID.join("\n") + "\n")
    raise "Lean failure #{err} #{out[0, 200]}" unless status.success? && err.empty?
    lines = out.lines(chomp: true)
    names = %w[source_matches valid_index column_major nan_dot nan_total multiplication_entry distinct_products exact_product_range exact_sum_range]
    axioms, statements = ML50::LeanAudit.consume(lines, names, namespace: "ML50.ExtendedIR.Matlab")
    raise "unsafe erasure" unless lines.pop(INVALID.size) == ["invalid"] * INVALID.size
    raise "model mismatch" unless lines == rows.map { |r| oracle(r) }
    reverse = File.read(output).gsub("\r\n", "\n")
    result = { seed: 134, ir: ir, lean: lines, inputs: rows, invalid: INVALID, axioms: axioms,
               statements: statements, reverse: reverse, native_status: "blocked", release_eligible: false }
    return result if model_only

    exe = File.expand_path(ENV.fetch("ML50_MATLAB_EXE", ""))
    unless File.file?(exe) && File.basename(exe).match?(/\Amatlab(?:\.exe)?\z/i)
      raise "licensed MATLAB R2025b required"
    end
    result[:source] = native(exe, source, rows)
    result[:regenerated] = native(exe, reverse, rows)
    raise "native mismatch" unless result[:source] == lines && result[:regenerated] == lines
    result[:mutants] = CHANGES.map do |a, b|
      variant = source.sub(a, b)
      actual = native(exe, variant, rows)
      i = actual.each_index.find { |j| actual[j] != lines[j] }
      raise "surviving MATLAB mutation" unless i
      raise "unstable witness" unless native(exe, variant, [rows[i]]) == [actual[i]]
      { change: [a, b], input: rows[i], expected: lines[i], actual: actual[i] }
    end
    result.merge(native_status: "observed")
  end
end

if $PROGRAM_NAME == __FILE__
  abort "usage: ruby tools/ml50_matlab.rb [--model-only]" unless ARGV.empty? || ARGV == ["--model-only"]
  Dir.mktmpdir { |dir| puts JSON.generate(MatlabAggregate.verify(dir, model_only: !ARGV.empty?)) }
end

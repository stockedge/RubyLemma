# frozen_string_literal: true

require "open3"
require "tmpdir"
require "digest"

module VHDL145
  module_function
  ROOT = File.expand_path("..", __dir__)
  LEVELS = %w[U X 0 1 Z W L H -].freeze
  RESET = %w[0 1 X].freeze
  COUNT = 17_496
  MUTANTS = [
    ["rising_edge(clk)", "clk'event and clk = '1'"],
    ["en = '1'", "en = 'H'"],
    ["v := v + 1", "v := v - 1"],
    ["old_q := q", "old_q := v"],
    ["q <= v;", "q <= q;"],
    ["resets(r) = '1'", "resets(r) /= '0'"]
  ].freeze

  def inputs
    (0..7).to_a.product(LEVELS, LEVELS, RESET, LEVELS)
  end

  def reference
    inputs.map do |n, a, b, r, en|
      value = n
      if %w[01 0H L1 LH].include?(a+b)
        value = (n+1) & 7 if en == "1"
        value = 0 if r == "1"
      end
      "#{n} #{value} #{value}"
    end
  end

  def command(*args, input: "", dir: ROOT)
    out, err, status = Open3.capture3(*args, chdir: dir, stdin_data: input)
    raise "#{args.first} failed #{err[0,500]} #{out[0,300]}" unless status.success?
    out.gsub("\r\n", "\n")
  end

  def lean(input)
    command("lake", "env", "lean", "--stdin", input: input)
  end

  def model
    driver = File.read(File.join(ROOT,"tools/ml50_vhdl.lean.in"))
    rows = lean(driver).lines.map(&:chomp)
    raise "Lean disagreement" unless rows.length == COUNT && rows == reference
    rows
  end

  def source
    File.read(File.join(ROOT,"test/fixtures/ml50/vhdl145/counter.vhd")).gsub("\r\n", "\n")
  end

  def emit(src)
    update = lean("import ML50.VHDL\n#eval IO.println ML50.ExtendedIR.VHDL.emitUpdate\n")
    raise "empty update" unless update.include?("if q = 7 then")
    result = src.sub(/^              if rising_edge\(clk\) then\n.*?^              end if;\n/m) { update }
    raise "missing update" if result == src
    result
  end

  def simulate(src)
    Dir.mktmpdir do |dir|
      File.write(File.join(dir, "counter.vhd"), src)
      command("ghdl", "-a", "--std=08", "counter.vhd", dir: dir)
      command("ghdl", "-e", "--std=08", "counter_test", dir: dir)
      rows = command("ghdl", "-r", "--std=08", "counter_test", "--assert-level=warning", dir: dir).lines.map(&:chomp)
      raise "incomplete trace" unless rows.length == COUNT && rows.all? { |s| s.match?(/\A[0-7] [0-7] [0-7]\z/) }
      rows
    end
  end

  def compare(expected, src, mutant: false)
    actual = simulate(src)
    i = actual.each_index.find { |n| actual[n] != expected[n] }
    puts Digest::SHA256.hexdigest(src), Digest::SHA256.hexdigest(actual.join("\n"))
    if i
      msg = "#{inputs[i].inspect} expected #{expected[i]} observed #{actual[i]}"
      raise msg unless mutant
      puts msg
    elsif mutant
      raise "surviving mutant"
    end
  end

  def native
    version = command("ghdl", "--version")
    raise version unless version.match?(/\AGHDL 4\.1\.0\b/) && version.include?("mcode")
    puts version
    rows = model
    src = source
    compare(rows, src)
    compare(rows, emit(src))
    MUTANTS.each do |from,to|
      raise "mutation site" unless src.scan(from).length == 1
      compare(rows, src.sub(from,to), mutant: true)
    end
  end
end

VHDL145.native if $PROGRAM_NAME == __FILE__

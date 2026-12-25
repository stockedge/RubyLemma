# frozen_string_literal: true

require "open3"
require "tmpdir"
require "digest"

module Zig150
  module_function

  ROOT = File.expand_path("..", __dir__)
  FIXTURE = File.join(ROOT, "test/fixtures/ml50/zig150")
  COUNT = 257**2
  MUTANTS = [
    ["sum[0] > 200", "sum[0] >= 200"],
    ["sum[1] != 0", "sum[1] == 0"],
    ["error.Missing;", "error.Limit;"],
    ["delta orelse return null", "delta orelse return 0"],
    ["ptr.* = sum[0]", "ptr.* = change"]
  ].freeze

  def read(file)
    File.binread(File.join(FIXTURE, file)).gsub("\r\n","\n")
  end

  def command(*args, dir: ROOT, input: "")
    out, err, status = Open3.capture3(*args, chdir: dir, stdin_data: input)
    raise "#{args.first} failed #{err[0,400]}" unless status.success? && err.empty?
    out.gsub("\r\n","\n")
  end

  def lean(expr)
    driver = File.read(File.join(ROOT,"tools/ml50_zig.lean.in"))
    command("lake","env","lean","--stdin",input: driver + "\n#eval #{expr}\n")
  end

  def lower(src, span)
    m = /\A(\d+) (\d+) (0|[1-9]\d{0,2})\n\z/.match(span)
    raise "expected one integer guard" unless m
    a,b,n = m.captures.map(&:to_i)
    raise "invalid byte" unless n <= 255 && src.byteslice(a...b) == n.to_s
    generated = lean("IO.println (ML50.ExtendedIR.Zig.emit #{n})")
    canonical = generated.sub("#{n} < sum[0]","sum[0] > #{n}")
    raise "unknown program" unless src == canonical && src.index("> #{n})") == a-2
    [n, generated]
  end

  def reference(limit)
    values = [nil] + (0..255).to_a
    values.product(values).map do |p,d|
      if p.nil?
        "257 256"
      elsif d.nil?
        "256 #{p}"
      elsif d > 255-p
        "258 #{p}"
      elsif d > limit-p
        "259 #{p}"
      else
        "#{p+d} #{p+d}"
      end
    end
  end

  def model(n)
    rows = lean("run150 #{n}").lines.map(&:chomp)
    raise "model mismatch" unless rows.size == COUNT && rows == reference(n)
    rows
  end

  def build(dir, name, mode)
    command("zig","build-exe","#{name}.zig","-O",mode,"-femit-bin=#{name}",dir:dir)
  end

  def check_safety(dir, mode)
    build(dir,"trap",mode)
    good, status = Open3.capture2e({"BYTE"=>"254"},"./trap",chdir:dir)
    raise "bad positive control" unless status.success? && good.strip == "255"
    bad, status = Open3.capture2e({"BYTE"=>"255"},"./trap",chdir:dir)
    raise "missing safety trap" unless !status.success? && bad.include?("integer overflow")
  end

  def compare(dir, mode, source, expected, mutant: false)
    File.binwrite(File.join(dir,"rule.zig"),source)
    build(dir,"driver",mode)
    actual = command("./driver",dir:dir).lines.map(&:chomp)
    raise "invalid execution" unless actual.length == COUNT && actual.all? { |r| r.match?(/\A\d+ \d+\z/) }
    i = expected.each_index.find { |j| actual[j] != expected[j] }
    puts [mode,Digest::SHA256.hexdigest(source),Digest::SHA256.hexdigest(actual.join("\n"))].join(" ")
    if i
      msg = "#{i.divmod(257)} expected #{expected[i]} got #{actual[i]}"
      raise msg unless mutant
      puts msg
    elsif mutant
      raise "surviving mutant"
    end
  end

  def native
    raise "Zig 0.14.1 required" unless command("zig","version").strip == "0.14.1"
    Dir.mktmpdir do |dir|
      %w[rule.zig driver.zig ast.zig trap.zig].each { |f| File.binwrite(File.join(dir,f),read(f)) }
      source = read("rule.zig")
      build(dir,"ast","Debug")
      span = command("./ast",dir:dir)
      puts span
      n,generated = lower(source,span)
      rows = model(n)
      %w[Debug ReleaseSafe ReleaseFast ReleaseSmall].each do |mode|
        check_safety(dir,mode) if %w[Debug ReleaseSafe].include?(mode)
        [source,generated].each { |s| compare(dir,mode,s,rows) }
      end
      MUTANTS.each do |from,to|
        raise "inactive mutation" unless source.scan(from).length == 1
        compare(dir,"Debug",source.sub(from,to),rows,mutant:true)
      end
    end
  end
end

Zig150.native if $PROGRAM_NAME == __FILE__

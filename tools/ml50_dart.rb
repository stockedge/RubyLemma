# frozen_string_literal: true

require "open3"
require "tmpdir"
require "digest"

module Dart141
  module_function

  ROOT = File.expand_path("..", __dir__)
  FIX = File.join(ROOT, "test/fixtures/ml50/dart141")
  LIMIT = 9_007_199_254_740_991

  def command(*argv, input: "", dir: ROOT)
    out, err, status = Open3.capture3(*argv, stdin_data: input, chdir: dir)
    raise "#{argv.first} failed #{err} #{out[0, 300]}" unless status.success?
    out.gsub("\r\n", "\n")
  end

  def lean(expr)
    driver = File.read(File.join(ROOT, "tools/ml50_dart.lean.in"))
    command("lake", "env", "lean", "--stdin", input: driver + "\n#eval #{expr}\n")
  end

  def reference(target)
    raise "unknown target" unless %w[vm js].include?(target)
    rows = ["precision #{target == 'vm' ? 2**53 + 1 : 2**53}"]
    rows << "overflow #{-2**63}" if target == "vm"
    values = [nil, -LIMIT, -2, -1, 0, 1, 2, 99, 100, 101, LIMIT-2, LIMIT-1, LIMIT, LIMIT+1]
    values.product(values).each do |b,d|
      outcome = if b.nil?
                  "missing"
                elsif d.nil?
                  "uninitialized"
                elsif b.negative? || d.negative? || b+d > LIMIT
                  "reject"
                else
                  "quote #{b+d}"
                end
      trace = b.nil? ? "resume" : "resume,read"
      rows << "#{b || 'null'} #{d || 'null'} start,pending,#{trace},complete #{outcome}"
    end
    rows
  end

  def validate(source)
    expected = lean("IO.println emit").sub("safe - d < base", "base > safe - d")
    raise "unsupported tariff" unless source == expected
  end

  def execute(dir, target)
    if target == "vm"
      command("dart", "main.dart", dir: dir)
    elsif target == "js"
      command("dart", "compile", "js", "-O1", "main.dart", "-o", "out.js", dir: dir)
      command("node", "-e", "globalThis.self=globalThis;require('./out.js')", dir: dir)
    else
      raise "unknown target"
    end.lines.map(&:chomp)
  end

  def native
    version = command("dart", "--version")
    raise version unless version.start_with?("Dart SDK version: 3.8.1 ")
    puts version, command("node", "--version")
    original = File.read(File.join(FIX, "fee.dart"))
    validate(original)
    generated = lean("IO.println emit")
    raise "emission failed" unless generated.include?("safe - d < base")
    Dir.mktmpdir do |dir|
      File.write(File.join(dir, "main.dart"), File.read(File.join(FIX, "main.dart")))
      path = File.join(dir, "fee.dart")
      [original, generated].each do |source|
        File.write(path, source)
        command("dart", "analyze", "--fatal-infos", ".", dir: dir)
        %w[vm js].each do |target|
          expected = reference(target)
          raise "model mismatch" unless lean("report .#{target}").lines.map(&:chomp) == expected
          actual = execute(dir, target)
          unless expected == actual
            i = (0...[actual.size, expected.size].max).find { |n| expected[n] != actual[n] }
            raise "#{target} row #{i} expected #{expected[i]} observed #{actual[i]}"
          end
          puts [target, Digest::SHA256.hexdigest(source), actual.size, Digest::SHA256.hexdigest(actual.join("\n"))].join(" ")
        end
      end
      [["base > safe - d", "base >= safe - d"], ["d < 0", "d < -1"],
       ["base + d", "base - d"]].each do |from, to|
        mutant = original.sub(from, to)
        raise "inactive mutant" if mutant == original
        File.write(path, mutant)
        actual = execute(dir, "vm")
        expected = reference("vm")
        raise "invalid mutant run" unless actual.length == expected.length
        i = expected.each_index.find { |n| actual[n] != expected[n] }
        raise "survived #{to}" unless i
        puts "#{to} row #{i} expected #{expected[i]} observed #{actual[i]}"
      end
    end
  end
end

Dart141.native if $PROGRAM_NAME == __FILE__

# frozen_string_literal: true

require "open3"
require "tmpdir"
require "digest"

module Caml142
  module_function

  ROOT = File.expand_path("..", __dir__)
  LO = -(2**30)
  HI = 2**30 - 1

  def domain
    atoms = [LO, LO+1, -2, -1, 0, 1, 2, HI-1, HI, :e7, :e8]
    atoms.product(atoms).flat_map do |a,b|
      [[a,b], [[a,1],[b,:e9]], [-1,[a,b]]]
    end
  end

  # Iterative preorder and a single modular reduction, independent of the
  # recursive Lean and Caml implementations.
  def reference(tree)
    stack = [tree]
    total = 0
    trace = +""
    until stack.empty?
      node = stack.pop
      case node
      when Integer
        raise RangeError unless (LO..HI).cover?(node)
        trace << "L"
        total += node
      when :e7, :e8, :e9
        return "#{trace}E error #{node.to_s[1..]}"
      when Array
        raise ArgumentError unless node.size == 2
        trace << "F"
        stack.push(node.last, node.first)
      else raise ArgumentError
      end
    end
    n = (total - LO) % (2**31) + LO
    "#{trace} #{%w[negative zero positive].fetch((n <=> 0)+1)} #{n}"
  end

  def command(*args, dir: ROOT, input: "")
    out, err, status = Open3.capture3(*args, chdir: dir, stdin_data: input)
    raise "#{args.first} #{err} #{out[0,300]}" unless status.success?
    out.lines.map(&:chomp)
  end

  def model
    driver = File.read(File.join(ROOT, "tools/ml50_caml_light.lean.in"))
    records = command("lake", "env", "lean", "--stdin", input: driver)
    expected = domain.map { |t| reference(t) }
    rows = records.map { |line| line.split("|", -1) }
    raise "bad record" unless rows.all? { |r| r.length == 2 && r.last.match?(/\Acheck \([A-Za-z0-9 (),-]+\);;\z/) }
    raise "domain mismatch" unless rows.length == 363 && rows.map(&:last).uniq.length == 363
    raise "Lean mismatch" unless rows.map(&:first) == expected
    [expected, rows.map(&:last)]
  end

  def run(source, calls)
    Dir.mktmpdir do |dir|
      File.write(File.join(dir, "oracle.ml"), source + "\n" + calls.join("\n") + "\n")
      command("camlc", "-o", "oracle", "oracle.ml", dir: dir)
      command("camlrun", "oracle", dir: dir)
    end
  end

  def native
    log, status = Open3.capture2e("camlc", "-v")
    raise "expected Caml Light 0.75" unless status.success? && log.match?(/\b0\.75(?![.\d])/)
    puts log
    expected, calls = model
    source = File.read(File.join(ROOT, "test/fixtures/ml50/caml142/score.ml"))
    actual = run(source, calls)
    unless actual == expected
      i = (0...[expected.size, actual.size].max).find { |n| expected[n] != actual[n] }
      raise "native mismatch #{calls[i]} expected #{expected[i]} observed #{actual[i]}"
    end
    puts [actual.size, Digest::SHA256.hexdigest(source), Digest::SHA256.hexdigest(actual.join("\n"))].join(" ")
    [["x + y", "x - y"], ["n < 0", "n <= 0"], ["Bad e)", "Bad (e + 1))"],
     ["let x = score a in\n      let y = score b", "let y = score b in\n      let x = score a"]].each do |before, after|
      mutant = source.sub(before, after)
      raise "inactive mutant" if mutant == source
      observed = run(mutant, calls)
      raise "invalid mutant output" unless observed.length == expected.length
      i = expected.each_index.find { |n| observed[n] != expected[n] }
      raise "survived #{after}" unless i
      puts "#{after} #{calls[i]} expected #{expected[i]} observed #{observed[i]}"
    end
  end
end

Caml142.native if $PROGRAM_NAME == __FILE__

# frozen_string_literal: true
require "digest"
require "tmpdir"
require "open3"

module Scala158
  module_function
  ROOT = File.expand_path("..", __dir__)
  NS = [-2**31, -2**31+1, -10, -1, 0, 1, 9, 10, 11, 2**31-1].freeze
  MUTANTS = [
    ["x + y","x - y"], ["x - y","x + y"],
    ["value >= policy.minimum","value > policy.minimum"],
    ['case None => "missing"','case None => "disabled"'],
    ["policy.minimum","10"]
  ].freeze

  def read(path)
    File.binread(File.join(ROOT,path)).gsub("\r\n", "\n")
  end

  def source
    read("test/fixtures/ml50/scala158/Auth.scala")
  end

  def command(*args, input: "", dir: ROOT)
    out, err, status = Open3.capture3(*args, chdir: dir, stdin_data: input)
    raise "failed #{args.first} #{err[0,500]} #{out[0,160]}" unless status.success?
    out.gsub("\r\n", "\n")
  end

  def lean(src)
    command("lake","env","lean","--stdin", input: src)
  end

  def emit
    lean("import ML50.Scala\n#eval IO.println ML50.ExtendedIR.Scala.emit\n")
  end

  def validate(src, generated)
    canonical = generated.sub("policy.minimum <= value","value >= policy.minimum")
    raise "unsupported program" unless src == canonical && src != generated
  end

  def reference
    NS.product(NS).flat_map do |x,y|
      %w[missing missing disabled disabled] + [x+y,x-y].flat_map do |n|
        signed = [n & 0xffffffff].pack("L<").unpack1("l<")
        [10,-1].map { |p| signed < p ? "deny" : "allow" }
      end
    end
  end

  def model
    rows = lean(read("tools/ml50_scala.lean.in")).lines.map(&:chomp)
    raise "model mismatch" unless rows.length == 800 && rows == reference
    rows
  end

  def classpath
    jars = read("adapters/ml50/scala/packages.sha256").lines.map do |line|
      digest, name = line.split
      path = File.expand_path(name, ENV.fetch("SCALA_JARS"))
      raise name unless Digest::SHA256.file(path).hexdigest == digest
      path
    end
    raise "missing dependencies" unless jars.uniq.size == 9
    jars.join(File::PATH_SEPARATOR)
  end

  def execute(src, cp, mutant: false)
    Dir.mktmpdir do |dir|
      File.binwrite(File.join(dir,"Auth.scala"),src)
      File.binwrite(File.join(dir,"Main.scala"),read("test/fixtures/ml50/scala158/Main.scala"))
      command("java","-cp",cp,"dotty.tools.dotc.Main","-classpath",cp,"-d",dir,
              "Auth.scala","Main.scala",dir:dir)
      tasty = File.binread(File.join(dir,"Auth.tasty"))
      raise "bad TASTy" unless tasty.unpack1("N") == 0x5ca1ab1f
      bytecode = command("javap","-c","-p","-classpath",dir,"Auth$",dir:dir)
      raise "dispatch" unless bytecode.match?(/invokeinterface.*Rule\.adjust/)
      %w[Some User Policy.minimum].each { |s| raise s unless bytecode.include?(s) } unless mutant
      rows = command("java","-cp",[dir,cp].join(File::PATH_SEPARATOR),"Main",dir:dir)
      puts [src,tasty,bytecode,rows].map { |s| Digest::SHA256.hexdigest(s) }.join(" ")
      values = rows.lines.map(&:chomp)
      raise "invalid trace" unless values.size == 800 && (values - %w[allow deny disabled missing]).empty?
      values
    end
  end

  def native
    cp = classpath
    raise "JDK 21 required" unless command("java","--version").match?(/\A\S+ 21\b/)
    src = source
    generated = emit
    validate(src,generated)
    expected = model
    [src,generated].each do |text|
      raise "JVM mismatch" unless execute(text,cp) == expected
    end
    MUTANTS.each do |from,to|
      actual = execute(src.sub(from,to),cp,mutant:true)
      indices = actual.each_index.select { |i| expected[i] != actual[i] }
      i = indices.first or raise "survived #{to}"
      puts "#{to} differences #{indices.size} row #{i} expected #{expected[i]} got #{actual[i]}"
    end
  end
end

Scala158.native if $PROGRAM_NAME == __FILE__

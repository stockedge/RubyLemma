# frozen_string_literal: true
require "digest"
require "tmpdir"
require "open3"

module Haskell157
  module_function
  ROOT = File.expand_path("..", __dir__)
  ATOMS = [:tree_bottom, :value_bottom, -2**63, -1, 0, 8, 9, 10,
           2**63-2, 2**63-1, 2**63, 2**100].freeze
  MUTANTS = [
    ["decide a || decide b", "decide a && decide b"],
    ["decide a || decide b", "decide b `seq` (decide a || decide b)"],
    ["if p then decide a else decide b", "if p then decide b else decide a"],
    ["x + 1 >= 10", "x + 1 > 10"],
    ["instance Points Integer where\n  qualifies x = x + 1",
     "instance Points Integer where\n  qualifies x = x - 1"]
  ].freeze

  def read(path)
    File.binread(File.join(ROOT,path)).gsub("\r\n", "\n")
  end

  def source
    read("test/fixtures/ml50/haskell157/Policy.hs")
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
    lean("import ML50.Haskell\n#eval IO.println ML50.Functional.Haskell.emit\n")
  end

  def validate(src, generated)
    canonical = generated.gsub("10 <= x + 1","x + 1 >= 10")
    raise "unsupported program" unless src == canonical && src != generated
  end

  def reference
    [:machine,:arbitrary].flat_map do |width|
      ATOMS.product(ATOMS).flat_map do |a,b|
        [[a,b],[a],[b],[a,b,:tree_bottom]].map do |path|
          status = "deny"
          path.each do |x|
            unless Integer === x
              status = "bottom"
              break
            end
            value = x + 1
            value = [value & (2**64-1)].pack("Q<").unpack1("q<") if width == :machine
            if value >= 10
              status = "allow"
              break
            end
          end
          status
        end
      end
    end
  end

  def model
    rows = lean(read("tools/ml50_haskell.lean.in")).lines.map(&:chomp)
    raise "model mismatch" unless rows.length == 1152 && rows == reference
    rows
  end

  def execute(src, optimization)
    Dir.mktmpdir do |dir|
      File.binwrite(File.join(dir,"Policy.hs"),src)
      File.binwrite(File.join(dir,"Main.hs"),read("test/fixtures/ml50/haskell157/Main.hs"))
      command("ghc","-XHaskell2010",optimization,"-fforce-recomp","-dcore-lint",
              "-ddump-parsed-ast","-ddump-simpl","-ddump-to-file","-dsuppress-uniques",
              "--make","Main.hs","-o","driver",dir:dir)
      ast = File.binread(File.join(dir,"Policy.dump-parsed-ast"))
      core = File.binread(File.join(dir,"Policy.dump-simpl"))
      raise "missing syntax or locations" unless ast.include?("Policy.hs:") && ast.include?("qualifies")
      raise "missing Core" unless core.include?("decide") && core.include?("Points")
      puts [optimization,src,ast,core].map { |s| Digest::SHA256.hexdigest(s) }.join(" ")
      rows = command("./driver",dir:dir).lines.map(&:chomp)
      raise "malformed observations" unless rows.length == 1152 && (rows - %w[allow deny bottom]).empty?
      rows
    end
  end

  def native
    version = command("ghc","--numeric-version").strip
    raise "requires GHC 9.6.7" unless version == "9.6.7"
    puts version
    src = source
    generated = emit
    validate(src,generated)
    expected = model
    %w[-O0 -O2].each do |opt|
      [src,generated].each do |text|
        actual = execute(text,opt)
        raise "native disagreement" unless expected == actual
        puts [opt,actual.size,Digest::SHA256.hexdigest(actual.join("\n"))].join(" ")
      end
    end
    MUTANTS.each do |from,to|
      mutant = src.sub(from) { to }
      raise "inactive mutation" if mutant == src
      actual = execute(mutant,"-O0")
      i = actual.each_index.find { |j| actual[j] != expected[j] }
      raise "survived #{to}" unless i
      puts "#{to} row #{i} expected #{expected[i]} got #{actual[i]}"
    end
  end
end

Haskell157.native if $PROGRAM_NAME == __FILE__

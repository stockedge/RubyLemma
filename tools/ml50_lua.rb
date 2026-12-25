# frozen_string_literal: true

require "open3"
require "tmpdir"
require "digest"

module Lua143
  module_function
  ROOT = File.expand_path("..", __dir__)
  FIX = File.join(ROOT, "test/fixtures/ml50/lua143")
  LUA = ENV.fetch("LUA", "lua")
  LUAC = ENV.fetch("LUAC", "luac")

  def oracle(enabled, amount, limit)
    if amount.nil? || limit.nil?
      "3 false hole nil false"
    elsif !amount.is_a?(Integer) || !limit.is_a?(Integer)
      "3 false wrongType nil false"
    elsif !enabled
      "3 false disabled #{amount} false"
    elsif amount >= limit
      "3 true allowed #{amount} true"
    else
      "3 false below #{amount} false"
    end
  end

  def reference
    nums = [nil, false, "0", 0.0, -2**63, -1, 0, 1, 2**63-1]
    ["3 false shape nil false"] * 2 + [nil,false,true,0,0.0,""].product(nums,nums).map { |r| oracle(*r) }
  end

  def cmd(*args, input: "", dir: ROOT)
    out, err, status = Open3.capture3(*args, chdir: dir, stdin_data: input)
    raise "#{args.first} #{err} #{out[0,300]}" unless status.success?
    out.gsub("\r\n", "\n")
  end

  def model
    input = File.read(File.join(ROOT, "tools/ml50_lua.lean.in"))
    cmd("lake", "env", "lean", "--stdin", input: input).lines.map(&:chomp)
  end

  def emitted
    cmd("lake", "env", "lean", "--stdin", input: "import ML50.Lua\n#eval IO.println ML50.ExtendedIR.Lua.emit\n")
  end

  def check_source(source, generated)
    raise "unsupported rule" unless generated.include?("limit > amount") &&
      [generated, generated.sub("limit > amount", "amount < limit")].include?(source)
  end

  def execute(dir, src)
    File.write(File.join(dir, "rule.lua"), src)
    cmd(LUAC, "-p", "rule.lua", dir: dir)
    cmd(LUA, "-E", "main.lua", dir: dir).lines.map(&:chomp)
  end

  def native
    [LUA, LUAC].each do |tool|
      version = cmd(tool, "-v")
      raise version unless version.start_with?("Lua 5.4.8 ")
      puts version
    end
    expected = reference
    raise "Lean mismatch" unless expected.length == 488 && model == expected
    original = File.read(File.join(FIX, "rule.lua"))
    generated = emitted
    check_source(original, generated)
    raise "missing inverse" if original == generated
    Dir.mktmpdir do |dir|
      File.write(File.join(dir,"main.lua"), File.read(File.join(FIX,"main.lua")))
      [original, generated].each do |source|
        actual = execute(dir, source)
        if actual != expected
          i = (0...[actual.size, expected.size].max).find { |n| expected[n] != actual[n] }
          raise "row #{i} expected #{expected[i]} observed #{actual[i]}"
        end
        puts [actual.length, Digest::SHA256.hexdigest(source), Digest::SHA256.hexdigest(actual.join("\n"))].join(" ")
      end
      [["amount < limit","amount <= limit"], ["not enabled","enabled == nil"],
       ["amount == nil","amount == false"], ['math.type(amount) ~= "integer"', 'type(amount) ~= "number"'],
       ['"hole", nil', '"hole"'], ["rawget(row, 2)", "rawget(row, 5)"]].each do |from,to|
        mutant = original.sub(from,to)
        raise "inactive mutation" if mutant == original
        actual = execute(dir, mutant)
        raise "invalid run" unless actual.length == expected.length
        i = expected.each_index.find { |n| actual[n] != expected[n] }
        raise "survived #{to}" unless i
        puts "#{to} row #{i} expected #{expected[i]} observed #{actual[i]}"
      end
    end
  end
end

Lua143.native if $PROGRAM_NAME == __FILE__

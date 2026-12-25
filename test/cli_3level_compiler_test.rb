#!/usr/bin/env ruby
# frozen_string_literal: true

require "json"
require "open3"
require "tmpdir"

ROOT = File.expand_path("..", __dir__)
FIXTURES = File.join(__dir__, "fixtures")
ENV_LEAN = { "PATH" => "#{File.expand_path("~/.elan/bin")}:#{ENV.fetch("PATH", "")}" }.freeze

def assert(condition, message)
  raise "FAIL: #{message}" unless condition
end

def find_ruby4
  [ENV["RUBY_BIN"], `mise where ruby@4.0.10 2>/dev/null`.strip.then { |d| d.empty? ? nil : File.join(d, "bin", "ruby") }, RbConfig.ruby]
    .compact
    .find do |bin|
      next false unless File.executable?(bin)

      out, _err, st = Open3.capture3(bin, "-e", "puts RUBY_VERSION")
      st.success? && out.strip.split(".").first.to_i >= 4
    end
end

ruby4 = find_ruby4
raise "CRuby >= 4.0 required to test import-ruby-dynamic / compile-ruby Level 3" unless ruby4

Dir.mktmpdir("lean-ruby-3level-") do |dir|
  # 1. import-ruby-dynamic standalone Lean generation + execution under lake env lean
  dyn_rb = File.join(dir, "dyn_sample.rb")
  File.write(dyn_rb, <<~RUBY)
    x = 19
    y = 23
    x + y
  RUBY
  dyn_lean = File.join(dir, "DynSample.lean")
  stdout, stderr, status = Open3.capture3(
    ENV_LEAN, "lake", "exe", "lean_ruby", "import-ruby-dynamic",
    "--source", dyn_rb, "--ruby", ruby4, "--namespace", "DynSample",
    "--fragment", "arith_fragment", "--fuel", "200", "--out", dyn_lean, chdir: ROOT
  )
  assert(status.success?, "import-ruby-dynamic succeeds: #{stdout}#{stderr}")
  dyn_src = File.read(dyn_lean)
  assert(dyn_src.include?("import RubyCore.Booted") && dyn_src.include?("Fragment: `arith_fragment`"),
    "import-ruby-dynamic emits RubyCore module with provenance")

  eval_check = <<~LEAN

    #eval match DynSample.runProgram with
      | .value (.int 42) _ => true
      | _ => false
  LEAN
  File.write(dyn_lean, dyn_src + eval_check)
  stdout, stderr, status = Open3.capture3(ENV_LEAN, "lake", "env", "lean", dyn_lean, chdir: ROOT)
  assert(status.success? && stdout.strip == "true",
    "generated Level 3 Lean module compiles & executes to 42: #{stdout}#{stderr}")

  # 2. import-ruby-dynamic --run produces JSON result from rubycore
  stdout, stderr, status = Open3.capture3(
    ENV_LEAN, "lake", "exe", "lean_ruby", "import-ruby-dynamic",
    "--source", dyn_rb, "--ruby", ruby4, "--run", chdir: ROOT
  )
  assert(status.success?, "import-ruby-dynamic --run succeeds: #{stderr}")
  parsed = JSON.parse(stdout)
  assert(parsed["exception"].nil? && parsed["timed_out"] == false && parsed["result_repr"] == "42",
    "import-ruby-dynamic --run returns rubycore JSON result_repr 42: #{stdout}")

  # 3. import-ruby-dynamic rejects old Ruby with clear error
  if RbConfig.ruby != ruby4
    _o, err, st = Open3.capture3(
      ENV_LEAN, "lake", "exe", "lean_ruby", "import-ruby-dynamic",
      "--source", dyn_rb, "--ruby", RbConfig.ruby, chdir: ROOT
    )
    assert(!st.success? && err.include?("CRuby 4.0"), "rejects Ruby < 4.0 cleanly: #{err}")
  end

  # 4. compile-ruby --level 1 (strict)
  l1_rb = File.join(dir, "pure_arith.rb")
  l1_rbs = File.join(dir, "pure_arith.rbs")
  File.write(l1_rb, <<~RUBY)
    module PureArith
      def self.step(x, y)
        (x + y) * 2
      end
    end
  RUBY
  File.write(l1_rbs, <<~RBS)
    module PureArith
      def self.step: (Integer x, Integer y) -> Integer
    end
  RBS
  l1_out = File.join(dir, "L1.lean")
  _o, err, st = Open3.capture3(
    ENV_LEAN, "lake", "exe", "lean_ruby", "compile-ruby",
    "--level", "1", "--source", l1_rb, "--rbs", l1_rbs, "--out", l1_out, chdir: ROOT
  )
  assert(st.success?, "compile-ruby --level 1 succeeds on pure arithmetic: #{err}")
  assert(File.read(l1_out).include?("Compiler route: Level 1"), "level 1 header emitted")

  # Level 3 exit code 3 propagation on unsupported syntax (`ls`)
  bad_l3 = File.join(dir, "bad_l3.rb")
  File.write(bad_l3, "`ls`\n")
  _o, err, st = Open3.capture3(
    ENV_LEAN, "lake", "exe", "lean_ruby", "import-ruby-dynamic",
    "--source", bad_l3, "--ruby", ruby4, chdir: ROOT
  )
  assert(st.exitstatus == 3 && err.include?("backtick"),
    "import-ruby-dynamic preserves exit code 3 on unsupported syntax: status=#{st.exitstatus} err=#{err}")

  _o, err, st = Open3.capture3(
    ENV_LEAN, "lake", "exe", "lean_ruby", "compile-ruby",
    "--level", "auto", "--source", bad_l3, "--ruby", ruby4, chdir: ROOT
  )
  assert(st.exitstatus == 3 && err.include?("backtick"),
    "compile-ruby --level auto preserves exit code 3 when Level 3 declines: status=#{st.exitstatus} err=#{err}")

  # Level 1 must fail closed without falling back on effectful code or missing RBS
  _o, err, st = Open3.capture3(
    ENV_LEAN, "lake", "exe", "lean_ruby", "compile-ruby",
    "--level", "1", "--source", File.join(FIXTURES, "level2_effects.rb"),
    "--rbs", File.join(FIXTURES, "level2_effects.rbs"), chdir: ROOT
  )
  assert(!st.success?, "compile-ruby --level 1 fails closed on effects: #{err}")

  _o, err, st = Open3.capture3(
    ENV_LEAN, "lake", "exe", "lean_ruby", "compile-ruby",
    "--level", "1", "--source", dyn_rb, chdir: ROOT
  )
  assert(!st.success? && err.include?("requires --rbs"), "compile-ruby --level 1 requires --rbs")

  # 5. compile-ruby --level 2 (strict)
  l2_out = File.join(dir, "L2.lean")
  _o, err, st = Open3.capture3(
    ENV_LEAN, "lake", "exe", "lean_ruby", "compile-ruby",
    "--level", "2", "--source", File.join(FIXTURES, "level2_effects.rb"),
    "--rbs", File.join(FIXTURES, "level2_effects.rbs"), "--out", l2_out, chdir: ROOT
  )
  assert(st.success?, "compile-ruby --level 2 succeeds: #{err}")
  assert(File.read(l2_out).include?("Compiler route: Level 2"), "level 2 header emitted")

  # 6. compile-ruby --level auto routing across all 3 levels
  auto1 = File.join(dir, "Auto1.lean")
  _o, err, st = Open3.capture3(
    ENV_LEAN, "lake", "exe", "lean_ruby", "compile-ruby",
    "--level", "auto", "--source", l1_rb, "--rbs", l1_rbs, "--out", auto1, chdir: ROOT
  )
  assert(st.success? && !err.include?("Warning:"), "auto routes pure RBS Ruby to Level 1 with no fallback warnings: #{err}")
  assert(File.read(auto1).include?("Compiler route: Level 1"), "auto1 selected Level 1")

  auto2 = File.join(dir, "Auto2.lean")
  _o, err, st = Open3.capture3(
    ENV_LEAN, "lake", "exe", "lean_ruby", "compile-ruby",
    "--level", "auto", "--source", File.join(FIXTURES, "level2_effects.rb"),
    "--rbs", File.join(FIXTURES, "level2_effects.rbs"), "--out", auto2, chdir: ROOT
  )
  assert(st.success? && err.include?("routed to Level 2"), "auto routes effectful Ruby to Level 2 with warning: #{err}")
  assert(File.read(auto2).include?("Compiler route: Level 2"), "auto2 selected Level 2")

  # Auto fallback to Level 3 with --rbs on loop construct (rejected by L1 & L2) + without --rbs
  loop_rb = File.join(dir, "loop_fallback.rb")
  loop_rbs = File.join(dir, "loop_fallback.rbs")
  File.write(loop_rb, <<~RUBY)
    module LoopMod
      def self.sum_to(n)
        acc = 0
        i = 0
        while i <= n
          acc = acc + i
          i = i + 1
        end
        acc
      end
    end
  RUBY
  File.write(loop_rbs, "module LoopMod\n  def self.sum_to: (Integer n) -> Integer\nend\n")
  auto3_rbs = File.join(dir, "Auto3Rbs.lean")
  _o, err, st = Open3.capture3(
    ENV_LEAN, "lake", "exe", "lean_ruby", "compile-ruby",
    "--level", "auto", "--source", loop_rb, "--rbs", loop_rbs, "--ruby", ruby4, "--out", auto3_rbs, chdir: ROOT
  )
  assert(st.success? && err.include?("fell back to Level 3 RubyCore"),
    "auto falls back to Level 3 with explicit warning explaining L1/L2 rejection: #{err}")
  src3 = File.read(auto3_rbs)
  assert(src3.include?("RubyCore.Booted") && src3.include?("Level 1:") && src3.include?("Level 2:"),
    "Level 3 auto fallback includes provenance header with L1/L2 rejection reasons")

  auto3_no_rbs = File.join(dir, "Auto3NoRbs.lean")
  _o, err, st = Open3.capture3(
    ENV_LEAN, "lake", "exe", "lean_ruby", "compile-ruby",
    "--level", "auto", "--source", dyn_rb, "--ruby", ruby4, "--out", auto3_no_rbs, chdir: ROOT
  )
  assert(st.success? && err.include?("no --rbs provided"),
    "auto without --rbs warns before routing to Level 3: #{err}")
end

puts "CLI 3-LEVEL COMPILER CHECKS PASSED (14 assertions)."

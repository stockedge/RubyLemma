# frozen_string_literal: true
require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_nested_assign"

class GenNestedAssignTest < Minitest::Test
  SOURCE = <<~RUBY
    def f(x, y, z)
      a, (b, c) = x, [y, z]
      [a, b, c]
    end
  RUBY

  def check_source(source, compiled: nil)
    Dir.mktmpdir { |dir| RailsFormal::GenNestedAssign.check(source, dir, compiled: compiled) }
  end

  def test_symbolic_translation_and_runtime
    [SOURCE,
     "def f(x,y,z); a,(b,c)=z,[x,y]; [b,c,a]; end",
     "def f(x,y,z); a,(b,c)=x,[y,z]; a,(b,c)=c,[a,b]; [b,c,a]; end",
     "def f(x,y,z); (a,(b,c)),d=[[x,[y,z]],z]; [a,b,d]; end",
     "def f(x,y,z); a,(b,c),d=x,[y,z],x; [d,b,c]; end"].each do |src|
      mod = Module.new
      mod.module_eval(src)
      obj = Object.new.extend(mod)
      [-7,0,9].repeated_permutation(3) { |args| assert_equal args, obj.f(*args) }
      result = check_source(src)
      assert_equal "proved", result["status"], result.inspect
      assert_equal "unknown", result["whole_program"]
    end
  end

  def test_changed_bytecode_even_for_unused_slots
    source = SOURCE.sub("[a, b, c]", "[a]")
    altered = source.sub("[y, z]", "[z, y]")
    assert_equal "proved", check_source(source)["status"]
    result = check_source(source, compiled: RubyVM::InstructionSequence.compile(altered))
    assert_equal "unknown", result["status"]
    assert_includes result.fetch("diagnostic"), "error"
  end

  def test_cli_keeps_input_bytes_and_refuses_existing_directory
    require "open3"
    Dir.mktmpdir do |dir|
      input = File.join(dir,"source.rb")
      out = File.join(dir,"proof")
      bytes = SOURCE.gsub("\n", "\r\n")
      File.binwrite(input, bytes)
      cmd = [RbConfig.ruby, File.expand_path("../tools/gen_nested_assign.rb",__dir__), input, out]
      text, status = Open3.capture2e(*cmd)
      assert status.success?, text
      report = JSON.parse(File.binread(File.join(out,"report.json")))
      assert_equal Digest::SHA256.hexdigest(bytes), report["sha256_source"]
      assert_equal Digest::SHA256.file(File.join(out,report["file"])).hexdigest, report["sha256"]
      refute Open3.capture2e(*cmd).last.success?
    end
  end

  def test_rejects_implicit_conversion_and_effects
    ["y", "[y]", "[y,z,x]", "[*y,z]", "[puts(y),z]"].each do |rhs|
      assert_equal "unknown", check_source(SOURCE.sub("[y, z]", rhs))["status"]
    end
  end
end

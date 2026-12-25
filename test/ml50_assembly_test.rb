# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/ml50/profile_evidence"

class ML50AssemblyTest < Minitest::Test
  def setup
    @data = JSON.parse(File.read(File.expand_path("../audit/ml50-assembly-129.json", __dir__)))
  end

  def test_signed_unsigned_flags_and_conditional_store
    ML50::ProfileEvidence.validate_domain!(@data, 129)
    assert_equal "0 100 1 0 0 0 0", ML50::ProfileEvidence.assembly_result(99, 1)
    assert_equal "2 100 1 0 0 0 0", ML50::ProfileEvidence.assembly_result(100, 1)
    assert_equal "1 127 1 0 1 0 1", ML50::ProfileEvidence.assembly_result(127, 1)
    assert_equal "1 222 1 0 0 0 1", ML50::ProfileEvidence.assembly_result(222, 1)
    assert_equal "2 223 1 0 0 0 1", ML50::ProfileEvidence.assembly_result(223, 1)
    assert_equal "0 0 128 1 1 1 0", ML50::ProfileEvidence.assembly_result(128, 128)
    assert_equal "0 0 1 1 0 1 0", ML50::ProfileEvidence.assembly_result(255, 1)
  end

  def test_instruction_coverage
    lines = File.readlines(File.join(__dir__, "fixtures/ml50/assembly129/range.s"), chomp: true)
    addr = 0
    @data["ir"]["ops"].each do |node|
      line, first, last = node.fetch("span")
      name = lines.fetch(line - 1)[(first - 1)...last].split.first
      assert_equal({ "setc" => "setb", "setz" => "sete" }.fetch(name, name), node.fetch("operation"))
      assert_equal addr, node.fetch("address")
      addr += node.fetch("encoding").length / 2
    end
    assert_equal 47, addr
  end

  def test_all_mutants_and_entire_output_streams
    @data.fetch("mutants").each do |mutant|
      %w[actual output_sha256].each do |key|
        original = mutant.fetch(key)
        mutant[key] = "0" * 64
        assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@data, 129) }
        mutant[key] = original
      end
    end
  end

  def test_altered_operand_and_native_outputs
    [0, 1, 2].each do |index|
      entry = @data.fetch("log").fetch(index)
      original = entry.fetch("stdout")
      entry["stdout"] = "0" * 64
      assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@data, 129) }
      entry["stdout"] = original
    end
    @data["ir"]["ops"][7]["operands"] = "0x29"
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@data, 129) }
  end

  def test_missing_probe
    @data["add_flags"]["native"]["count"] -= 1
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@data, 129) }
  end

  def test_wrong_result_despite_agreement
    @data["observations"].each_value { |v| v["sha256"] = "a" * 64 }
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@data, 129) }
  end

  def test_unrepresentable_witness
    @data["mutants"].first["input"] = [0, 256]
    assert_raises(RuntimeError) { ML50::ProfileEvidence.validate_domain!(@data, 129) }
  end
end

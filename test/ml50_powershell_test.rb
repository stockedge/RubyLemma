require "minitest/autorun"
require_relative "../tools/ml50_powershell"

class PowerShell148Test < Minitest::Test
  def test_contract
    src = PowerShell148.read("test/fixtures/ml50/powershell148/measure.ps1")
    ir, generated = PowerShell148.lower(src.sub("-ge 10","-ge 9999"))
    assert_equal 9999, ir.fetch("limit")
    assert_includes generated, "9999L -le $sum"
    ["10.0","-1","10000","$other","(5 + 5)","10;"].each do |bad|
      error = assert_raises(RuntimeError) { PowerShell148.lower(src.sub("-ge 10","-ge #{bad}")) }
      assert_match(/parse error|expected bounded integer literal|unsupported syntax/, error.message)
    end
    ["[long]", "[double]"].each do |type|
      error = assert_raises(RuntimeError) { PowerShell148.lower(src.sub("[int]", type)) }
      assert_equal "unsupported syntax", error.message
    end
  end
end

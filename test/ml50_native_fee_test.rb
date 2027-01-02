# frozen_string_literal: true

require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "rbconfig"
require "tmpdir"

class ML50NativeFeeTest < Minitest::Test
  ROOT = File.expand_path("fixtures/ml50/dogfood", __dir__)

  def test_shared_domain_and_explicit_contract_difference
    out, err, status = compare(ROOT)
    assert status.success?, err
    report = JSON.parse(out)
    assert_equal 3008, report.fetch("ruby_oracle_pairs")
    assert_equal 3004, report.fetch("common_domain_pairs")
    assert report.fetch("null_pointer_status").eql?(2)
    assert report.fetch("null_pointer_statuses").eql?([[0, 2], [751, 2], [4_294_967_295, 2]])
    assert_equal (0..3).map { |r| [r, 78, 0, 1] },
                 report.fetch("incompatible_751").map { |row| row.values_at("role", "ruby_fee", "ruby_net", "native_status") }
  end

  def test_real_boundary_mutations_are_rejected
    [
      ["native/fee.c", "< 375U", "<= 375U", "common-domain mismatch: role=0 amount=375"],
      ["native/fee.c", "> 750U", "> 751U", "native 751 must reject"],
      ["native/fee.c",
       "if (fee_out == NULL) {\n        return 2;\n    }\n    if (amount > 750U) {\n        return 1;\n    }",
       "if (amount > 750U) {\n        return 1;\n    }\n    if (fee_out == NULL) {\n        return 2;\n    }",
       "NULL must return null error at amount=751"],
      ["ruby/authorization.rb", "<= 750", "<= 751", "Ruby policy mismatch at [1, 751]"]
    ].each do |file, before, after, reason|
      Dir.mktmpdir do |dir|
        %w[native ruby].each { |name| FileUtils.cp_r(File.join(ROOT, name), dir) }
        path = File.join(dir, file)
        source = File.read(path)
        assert_includes source, before
        File.write(path, source.sub(before, after))
        _, err, status = compare(dir)
        refute status.success?
        assert_includes err, reason
      end
    end
  end

  def test_ctypes_probe_rejects_non_integer_and_out_of_uint32_inputs
    python = ENV.fetch("PYTHON_BIN", "python3")
    [true, 375.5, -1, 0x1_0000_0000].each do |amount|
      out, err, status = Open3.capture3(python, File.join(ROOT, "native/call_fee.py"), File.join(ROOT, "native/fee.c"),
                                        stdin_data: JSON.generate([amount]))
      refute status.success?
      assert_empty out
      assert_includes err, "expected uint32 amounts"
    end
  end

  private

  def compare(dir)
    Open3.capture3(RbConfig.ruby, File.join(dir, "native/compare_fee.rb"))
  end
end

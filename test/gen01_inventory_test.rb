# frozen_string_literal: true

require "digest"
require "fileutils"
require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen01_inventory"

class Gen01InventoryTest < Minitest::Test
  Inventory = RailsFormal::Gen01Inventory

  def with_app
    Dir.mktmpdir("gen01-inventory") do |dir|
      yield dir
    end
  end

  def write(path, content)
    FileUtils.mkdir_p(File.dirname(path))
    File.binwrite(path, content)
    path
  end

  def assert_string_keys(value, trail = [])
    case value
    when Hash
      value.each do |key, child|
        assert_kind_of String, key, "non-string key at #{trail.inspect}"
        assert_string_keys(child, trail + [key])
      end
    when Array
      value.each_with_index { |child, index| assert_string_keys(child, trail + [index]) }
    end
  end

  def test_missing_or_empty_root_is_safe_and_never_claims_completeness_or_proof
    result = Inventory.scan(File.join(Dir.tmpdir, "gen01-inventory-does-not-exist-#{Process.pid}"))
    assert_equal [], result.fetch("files")
    assert_equal false, result.fetch("complete")
    assert_equal false, result.fetch("proof")
    refute_equal "complete", result.fetch("status")
    assert_equal false, result.dig("execution", "target_code_executed")
    assert(result.fetch("limitations").any? { |line| line.include?("not a claim of completeness") })
    assert_kind_of Array, result.fetch("diagnostics")
    assert_string_keys(result)

    blank = Inventory.scan("")
    assert_equal [], blank.fetch("files")
    assert_equal false, blank.fetch("summary_complete") if blank.key?("summary_complete")
  end

  def test_single_missing_and_non_spec_paths_do_not_raise
    with_app do |dir|
      support = write(File.join(dir, "spec", "support.rb"),
                      "describe 'single' do\n  it('works') { expect(1).to eq(1) }\nend\n")
      result = Inventory.scan(support)
      assert_equal 1, result.fetch("files").length
      assert_equal "support.rb", result.dig("files", 0, "path")
      assert_equal 1, result.dig("files", 0, "examples").length

      missing = File.join(dir, "spec", "missing_spec.rb")
      missing_result = Inventory.scan(missing)
      assert_equal [], missing_result.fetch("files")
      assert(missing_result.fetch("diagnostics").any? { |row| row["kind"] == "path_error" })
    end
  end

  def test_recursive_discovery_ignores_symlinks_and_uses_raw_byte_digest
    with_app do |dir|
      content = "RSpec.describe \"CRLF\" do\r\n  it \"works\" do\r\n    expect(1).to eq(1)\r\n  end\r\nend\r\n"
      spec = write(File.join(dir, "spec", "models", "deep", "cart_spec.rb"), content)
      write(File.join(dir, "spec", "support", "helper.rb"), "RSpec.describe 'not a spec file' do; end\n")
      outside = write(File.join(dir, "outside_target.rb"),
                      "RSpec.describe 'outside' do; it('x') { expect(1).to eq(1) }; end\n")

      symlink_created = false
      link = File.join(dir, "spec", "linked_spec.rb")
      begin
        File.symlink(outside, link)
        symlink_created = true
      rescue NotImplementedError, SystemCallError
        symlink_created = false
      end

      result = Inventory.scan(dir)
      files = result.fetch("files")
      assert_equal ["spec/models/deep/cart_spec.rb"], files.map { |row| row["path"] }
      file = files.first
      assert_equal Digest::SHA256.hexdigest(File.binread(spec)), file.fetch("source_sha256")
      assert_equal "analyzed", file.fetch("status")
      assert_equal 1, file.fetch("examples").length
      if symlink_created
        assert_equal 1, result.dig("counts", "symlinks_skipped")
        refute files.any? { |row| row["path"].include?("linked_spec") }
      end
      assert_string_keys(result)
    end
  end

  def test_examples_metadata_pending_skipped_implicit_subject_matchers_and_lines
    with_app do |dir|
      source = <<~RUBY
        RSpec.describe "Cart" do
          subject(:cart) { Object.new }
          let(:unused) { 1 }
          before(:each) { setup }
          shared_examples "shared behavior" do
            it "shared item" do
              expect(subject).to be_truthy
            end
          end
          it_behaves_like "shared behavior"
          include_examples "shared behavior"
          it "computes total", :slow, type: :model do
            expect(cart).to eq(0)
            expect { raise "boom" }.not_to raise_error(RuntimeError)
          end
          it "is pending", pending: "later" do
            expect(1).to eq(1)
          end
          it "is skipped", skip: true do
            expect(1).to eq(1)
          end
          it "has no block"
          xit "explicitly pending" do
            expect(1).to eq(1)
          end
          it "uses implicit subject" do
            is_expected.to be_truthy
          end
          %w[a b].each do |value|
            it "generated \#{value}" do
              expect(value).to eq(value)
            end
          end
        end
      RUBY
      write(File.join(dir, "spec", "cart_spec.rb"), source)
      result = Inventory.scan(dir)
      file = result.fetch("files").first
      examples = file.fetch("examples")

      assert_equal 8, examples.length
      assert_equal file.fetch("source_sha256"),
                   Digest::SHA256.hexdigest(File.binread(File.join(dir, "spec", "cart_spec.rb")))
      assert_equal 1, file.fetch("shared_groups").length
      shared = file.fetch("shared_groups").first
      assert_equal "shared behavior", shared.fetch("name")
      assert_equal "shared_examples", shared.fetch("kind")
      assert_equal true, shared.fetch("template")

      include_sites = file.fetch("include_sites")
      assert_equal %w[it_behaves_like include_examples], include_sites.map { |row| row["kind"] }
      assert_equal ["shared behavior", "shared behavior"], include_sites.map { |row| row["name"] }
      assert(include_sites.all? { |row| row["shared_group_id"] == shared["id"] })
      assert(include_sites.all? { |row| row["expanded"] == false })

      computed = examples.find { |row| row["description"] == "computes total" }
      refute_nil computed
      assert_equal computed.fetch("id"), computed.fetch("definition_id")
      assert_includes computed.fetch("id"), "spec/cart_spec.rb"
      assert_equal true, computed.fetch("metadata")["slow"]
      assert_equal "model", computed.fetch("metadata")["type"]
      assert_equal true, computed.fetch("metadata")["type"].is_a?(String)
      assert_operator computed.fetch("end_line"), :>, computed.fetch("line")
      assert_equal "spec/cart_spec.rb", computed.fetch("path")
      assert_equal %w[eq raise_error], computed.fetch("matchers")
      assert_equal computed.fetch("matcher_names"), computed.fetch("matchers")
      assert_equal false, computed.fetch("pending")
      assert_equal false, computed.fetch("skipped")

      pending = examples.find { |row| row["description"] == "is pending" }
      assert_equal true, pending.fetch("pending")
      assert_equal "pending", pending.fetch("status")
      assert_equal "later", pending.fetch("pending_reason")

      skipped = examples.find { |row| row["description"] == "is skipped" }
      assert_equal true, skipped.fetch("skipped")
      assert_equal "skipped", skipped.fetch("status")

      no_block = examples.find { |row| row["description"] == "has no block" }
      assert_equal true, no_block.fetch("pending")
      assert_equal false, no_block.fetch("block")

      explicit = examples.find { |row| row["description"] == "explicitly pending" }
      assert_equal true, explicit.fetch("pending")

      implicit = examples.find { |row| row["description"] == "uses implicit subject" }
      assert_equal true, implicit.fetch("implicit_subject")
      assert(implicit.fetch("implicit_subject_uses").any? { |row| row["kind"] == "is_expected" })

      shared_example = examples.find { |row| row["description"] == "shared item" }
      assert_equal true, shared_example.fetch("template")
      assert_equal true, shared_example.fetch("in_shared_group")
      assert_equal shared.fetch("id"), shared_example.fetch("shared_group_id")
      assert_equal true, shared_example.fetch("implicit_subject")

      generated = examples.find { |row| row["description_dynamic"] == true }
      refute_nil generated
      assert_nil generated.fetch("description")
      assert_equal true, generated.fetch("dynamic")
      assert_equal "example", generated.fetch("status")
      assert(generated.fetch("unknowns").any? { |row| row["kind"] == "dynamic_example_generation" })

      assert_equal 1, file.fetch("hooks").length
      assert_equal "before", file.fetch("hooks").first["kind"]
      assert_equal "example", file.fetch("hooks").first["scope"]
      assert(file.fetch("diagnostics").any? { |row| row["kind"] == "hook" })
      assert(file.fetch("diagnostics").any? { |row| row["kind"] == "dynamic_generation" })
      assert(file.fetch("diagnostics").any? { |row| row["kind"] == "include_site" })
      assert_equal 1, file.fetch("subjects").length
      assert_equal "cart", file.fetch("subjects").first["name"]

      assert_equal 1, result.dig("counts", "files")
      assert_equal 8, result.dig("counts", "examples")
      assert_equal 3, result.dig("counts", "pending")
      assert_equal 1, result.dig("counts", "skipped")
      assert_equal 1, result.dig("counts", "shared_groups")
      assert_equal 2, result.dig("counts", "include_sites")
      assert_equal 1, result.dig("counts", "hooks")
      assert_equal 1, result.dig("counts", "dynamic_generation")
      assert_equal 2, result.dig("counts", "implicit_subject_examples")
      assert(result.dig("counts", "matcher_names").include?("eq"))
      assert(result.dig("counts", "matcher_names").include?("be_truthy"))
      assert_equal false, result.fetch("complete")
      assert_equal false, result.fetch("proof")
      assert_string_keys(result)
    end
  end

  def test_single_file_scan_and_invalid_syntax_are_safe
    with_app do |dir|
      good = write(File.join(dir, "one_spec.rb"),
                   "RSpec.describe 'One' do\n  it 'runs' do\n    expect(1).to eq(1)\n  end\nend\n")
      single = Inventory.scan(good)
      assert_equal ["one_spec.rb"], single.fetch("files").map { |row| row["path"] }
      assert_equal 1, single.dig("counts", "examples")
      assert_equal "example", single.dig("files", 0, "examples", 0, "status")

      bad = write(File.join(dir, "aa_bad_spec.rb"), "RSpec.describe 'Bad' do\n  it 'broken' do\n")
      result = Inventory.scan(dir)
      assert_equal %w[aa_bad_spec.rb one_spec.rb], result.fetch("files").map { |row| row["path"] }
      bad_file = result.fetch("files").first
      assert_equal "partial", bad_file.fetch("status")
      assert(bad_file.fetch("diagnostics").any? { |row| row["kind"] == "parse_error" })
      assert_operator result.dig("counts", "parse_errors"), :>=, 1
      assert_equal 1, result.fetch("files").last.fetch("examples").length

      invalid_bytes = "RSpec.describe 'x' do\n  it 'bad \xFF bytes' do\n  end\nend\n".b
      invalid = write(File.join(dir, "zz_invalid_spec.rb"), invalid_bytes)
      invalid_result = Inventory.scan(invalid)
      invalid_file = invalid_result.fetch("files").first
      assert_equal "unreadable", invalid_file.fetch("status")
      assert_equal Digest::SHA256.hexdigest(invalid_bytes), invalid_file.fetch("source_sha256")
      assert(invalid_file.fetch("diagnostics").any? { |row| row["kind"] == "invalid_encoding" })
      assert_string_keys(invalid_result)
    end
  end

  def test_hooks_dynamic_dispatch_mocks_and_shared_gaps_are_reported_as_unknowns_not_proof
    with_app do |dir|
      write(File.join(dir, "spec", "gap_spec.rb"), <<~RUBY)
        RSpec.describe "Gaps" do
          around(:each) { |example| example.run }
          it "uses mocks", focus: true do
            allow(Object).to receive(:new)
            pending
            expect(1).to eq(1)
          end
          it "uses eval" do
            eval("1 + 1")
          end
        end
        RSpec.configure do |config|
          config.before(:suite) { setup }
          config.include SomeHelpers
        end
      RUBY
      result = Inventory.scan(dir)
      file = result.fetch("files").first
      hooks = file.fetch("hooks")
      assert_equal %w[around before], hooks.map { |row| row["kind"] }
      assert_equal "suite", hooks.last["scope"]
      assert_equal true, hooks.last["configuration"]
      assert(file.fetch("unknowns").any? { |row| row["kind"] == "mock_or_stub" })
      assert(file.fetch("unknowns").any? { |row| row["kind"] == "dynamic_dispatch" })
      assert(file.fetch("unknowns").any? { |row| row["kind"] == "unexpanded_config_mixin" })
      assert(file.fetch("diagnostics").any? { |row| row["kind"] == "configuration" })

      focused = file.fetch("examples").find { |row| row["description"] == "uses mocks" }
      assert_equal true, focused.fetch("focused")
      assert_equal true, focused.fetch("pending")
      assert_equal false, focused.fetch("implicit_subject")
      assert(focused.fetch("unknowns").any? { |row| row["kind"] == "mock_or_stub" })

      assert_operator result.dig("counts", "unknowns"), :>, 0
      assert_equal false, result.fetch("proof")
      assert_equal false, result.fetch("complete")
    end
  end

  def test_scanning_never_executes_target_spec_code
    with_app do |dir|
      marker = File.join(dir, "executed.marker")
      write(File.join(dir, "spec", "danger_spec.rb"), <<~RUBY)
        File.binwrite(#{marker.inspect}, "top-level")
        RSpec.describe "Never runs" do
          File.binwrite(#{marker.inspect}, "group")
          it "does not run" do
            File.binwrite(#{marker.inspect}, "example")
            expect(1).to eq(1)
          end
        end
      RUBY
      result = Inventory.scan(dir)
      refute File.exist?(marker), "scan executed target spec code"
      assert_equal 1, result.dig("counts", "examples")
      assert_equal false, result.dig("execution", "target_code_executed")
      assert_equal 0, result.dig("execution", "subprocesses")
      assert_equal false, result.dig("execution", "network_used")
    end
  end
end

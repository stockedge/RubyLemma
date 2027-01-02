# frozen_string_literal: true

require "digest"
require "fileutils"
require "json"
require "minitest/autorun"
require "open3"
require "tmpdir"
require_relative "../tools/ml50_payment_recheck"

class ML50PaymentPacketsTest < Minitest::Test
  TOOL = File.expand_path("../tools/ml50_payment_packets.rb", __dir__)

  def test_list_keeps_language_prerequisites_separate
    out, err, status = Open3.capture3(RbConfig.ruby, TOOL, "--list")
    assert status.success?, err
    packets = JSON.parse(out)
    assert_equal %w[W95.2.kotlin W95.2.python W95.2.ruby W95.2.rust], packets.keys.sort
    assert packets.values.none? { |packet| packet.key?("next_work_id") }, "plan digest excludes per-run next work"
    { "rust" => "cargo", "python" => "flit_core==3.12.0", "ruby" => "bundler", "kotlin" => "gradle" }.each do |lang, tool|
      users = packets.values.select { |packet| packet.fetch("dependencies").include?(tool) }
      assert_equal [lang], users.map { |packet| packet.fetch("language") }
    end
  end

  def test_contradictory_receipt_cannot_publish_an_executed_packet
    Dir.mktmpdir do |dir|
      %w[tools test lib/rails_formal].each { |name| FileUtils.mkdir_p(File.join(dir, name)) }
      %w[tools/ml50_payment_packets.rb tools/ml50_payment_recheck.rb lib/rails_formal/checkout_git.rb].each do |name|
        FileUtils.cp(File.expand_path("../#{name}", __dir__), File.join(dir, name))
      end
      git_env = ENV.keys.grep(/\AGIT_/i).to_h { |key| [key, nil] }
      git_env.merge!("GIT_CONFIG_NOSYSTEM" => "1", "GIT_CONFIG_GLOBAL" => File::NULL)
      system(git_env, "git", "init", "--quiet", "--template=", chdir: dir, exception: true)
      system(git_env, "git", "-c", "user.name=Test", "-c", "user.email=test@example.invalid",
             "-c", "commit.gpgSign=false", "commit", "--quiet", "--allow-empty", "-m", "test", chdir: dir, exception: true)
      File.write(File.join(dir, "test/ml50_policy_consumers_test.rb"), <<~'RUBY')
        File.write(File.join(ENV.fetch("ML50_POLICY_REPORT_DIR"), "python.json"), "{}")
        puts "Run options: -n #{ARGV.fetch(1).inspect} --seed 95\n\n# Running:\n\n.\n\n"
        puts "Finished in 1.0s, 1.0 runs/s, 2.0 assertions/s.\n\n"
        puts "1 runs, 2 assertions, 0 failures, 0 errors, 0 skips"
        puts "1 runs, 2 assertions, 1 failures, 0 errors, 0 skips"
      RUBY
      out, err, status = Open3.capture3(RbConfig.ruby, "tools/ml50_payment_packets.rb", "W95.2.python", dir, chdir: dir)
      run = JSON.parse(out)
      assert_equal 0, run.fetch("exit")
      assert_equal "W95.2.python", run.fetch("next_work_id")
      assert_includes File.read(run.fetch("log")), "1 failures"
      assert_equal 1, status.exitstatus, err
      assert_equal "failed", run.fetch("result")
      refute run.key?("artifact_sha256")
    end
  end

  def test_unknown_task_cannot_select_an_arbitrary_command
    Dir.mktmpdir do |dir|
      _, err, status = Open3.capture3(RbConfig.ruby, TOOL, "../ruby", dir)
      assert_equal 2, status.exitstatus
      assert_includes err, "unknown"
      assert_empty Dir.children(dir)
    end
  end

  %w[rust python ruby kotlin].each do |language|
    define_method("test_resume_#{language}") do
      Dir.mktmpdir do |dir|
        id = "W95.2.#{language}"
        plan_out, plan_err, plan_status = Open3.capture3(RbConfig.ruby, TOOL, "--list")
        assert plan_status.success?, plan_err
        packet_sha256 = Digest::SHA256.hexdigest(JSON.generate(JSON.parse(plan_out).fetch(id)))
        stale = File.join(dir, "#{language}.json")
        File.write(stale, '{"status":"passed"}')
        failed, _, status = Open3.capture3({ "ML50_DOGFOOD_PYTHON" => File.join(dir, "missing") },
                                           RbConfig.ruby, TOOL, id, dir)
        assert_equal 1, status.exitstatus
        first = JSON.parse(failed)
        assert_equal "failed", first.fetch("result")
        assert_equal id, first.fetch("next_work_id")
        assert_equal packet_sha256, first.fetch("packet_sha256")
        refute first.key?("artifact_sha256")
        record_path = first.fetch("record")
        original_record = File.binread(record_path)
        [first.except("next_work_id"), first.merge("next_work_id" => "W95.5")].each do |tampered|
          File.binwrite(record_path, JSON.generate(tampered))
          pin = Digest::SHA256.file(record_path).hexdigest
          error = assert_raises(PaymentRecheck::Rejection) do
            PaymentRecheck.check(id, File.dirname(record_path), pin, dir)
          end
          assert_equal "next_work_mismatch", error.message
        end
        File.binwrite(record_path, original_record)
        out, err, status = Open3.capture3(RbConfig.ruby, TOOL, id, dir)
        run = JSON.parse(out)
        assert status.success?, err + File.read(run.fetch("log"))
        assert_equal id, run.fetch("id")
        assert_equal "executed", run.fetch("result")
        assert_equal "W95.3", run.fetch("next_work_id")
        assert_equal packet_sha256, run.fetch("packet_sha256")
        refute_equal first.fetch("log"), run.fetch("log")
        assert_equal first, JSON.parse(File.read(first.fetch("record")))
        assert_equal run, JSON.parse(File.read(run.fetch("record")))
        assert_equal '{"status":"passed"}', File.read(stale)
        artifact = run.fetch("artifact")
        assert_equal File.dirname(run.fetch("record")), File.dirname(artifact)
        assert_equal Digest::SHA256.file(artifact).hexdigest, run.fetch("artifact_sha256")
        data = JSON.parse(File.read(artifact))
        if language == "ruby"
          assert_equal [[1, 251], [0, 375]], data.fetch("mutants").map { |m| m.fetch("minimum") }
        else
          assert_equal language, data.fetch("language")
          assert_equal 3008, data.fetch("rows").length
        end
      end
    end
  end
end

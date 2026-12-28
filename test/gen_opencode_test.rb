require "minitest/autorun"
require_relative "../lib/rails_formal/gen_opencode"
require_relative "../lib/rails_formal/gen_app"

class GenOpencodeTest < Minitest::Test
  def request
    {"kind"=>RailsFormal::Gen03::REQUEST_KIND, "target"=>"PrivateClass.run", "input_type"=>"Int",
     "output_type"=>"Int", "variables"=>{"x"=>"Int"}, "allowed_evidence_ids"=>["private_spec.rb:1"],
     "expectations"=>[{"id"=>"private_spec.rb:1", "input"=>[17], "expected"=>18, "positive"=>true}]}
  end

  def test_timeout_releases_worker_directory
    require "rbconfig"
    adapter = RailsFormal::GenOpencode.new
    Dir.mktmpdir do |dir|
      marker = File.join(dir,"ready")
      worker = 'File.write(ARGV.fetch(0),Dir.pwd); sleep 5'
      launcher = 'Process.wait(Process.spawn(RbConfig.ruby,"-e",*ARGV))'
      command = [RbConfig.ruby,"-e",launcher,worker,marker]
      error = assert_raises(RailsFormal::GenOpencode::TimeoutError) do
        adapter.send(:run_provider,"synthetic",command,1.5)
      end
      assert_equal "OpenCode timeout",error.message
      refute File.exist?(File.read(marker))
    end
  end

  def test_timeout_does_not_stop_parallel_proposal_or_accept_partial_output
    require "rbconfig"
    adapter = RailsFormal::GenOpencode.new
    slow = [RbConfig.ruby,"-e",'STDOUT.sync=true; puts "{}"; sleep 5']
    sibling = [RbConfig.ruby,"-e",'sleep 1; print STDIN.read']
    parallel = Thread.new { adapter.send(:run_provider,"independent",sibling,6) }
    begin
      assert_raises(RailsFormal::GenOpencode::TimeoutError) do
        adapter.send(:run_provider,"partial",slow,0.5)
      end
      assert_equal "independent",parallel.value
    ensure
      parallel.join
    end
    failed = [RbConfig.ruby,"-e",'puts "{}"; exit 1']
    error = assert_raises(ArgumentError) { adapter.send(:run_provider,"failed",failed,5) }
    assert_equal "OpenCode failed",error.message
  end

  def test_interrupted_proposal_reaps_worker_before_cleanup
    require "rbconfig"
    Dir.mktmpdir do |dir|
      marker = File.join(dir,"started")
      worker = 'File.write(ARGV.fetch(0),Dir.pwd); sleep 5'
      thread = Thread.new do
        Thread.current.report_on_exception = false
        RailsFormal::GenOpencode.new.send(:run_provider,"synthetic",[RbConfig.ruby,"-e",worker,marker],10)
      end
      begin
        150.times do
          break if File.size?(marker)
          sleep 0.02
        end
        work = File.read(marker)
        thread.raise(Interrupt,"cancelled")
        error = assert_raises(Interrupt) { thread.value }
        assert_equal "cancelled",error.message
        refute File.exist?(work)
      ensure
        thread.kill if thread.alive?
      end
    end
  end

  def test_redacted_data_and_reference_binding
    adapter = RailsFormal::GenOpencode.new
    mock = lambda { |text|
      refute_includes text, "PrivateClass"
      refute_includes text, "private_spec"
      assert_includes text, "17"
      JSON.generate({"type"=>"text", "part"=>{"text"=>JSON.generate({"target"=>"rule","evidence_ids"=>["e0"],"body"=>{}})}})
    }
    adapter.define_singleton_method(:invoke) { |text| mock.call(text) }
    result = adapter.propose(request)
    assert_equal ["private_spec.rb:1"], result["evidence_ids"]
    assert_equal "PrivateClass.run", result["target"]
  end

  def test_reject_tool_use_and_non_json
    ["not json", '{"type":"tool_use"}', '{"type":"error"}'].each do |s|
      adapter = RailsFormal::GenOpencode.new
      adapter.define_singleton_method(:invoke) { |_| s }
      assert_raises(ArgumentError) { adapter.propose(request) }
    end
  end
  def test_negative_booleans_are_explained_without_using_actual
    data = request.merge("output_type"=>"Bool", "expectations"=>[
      {"id"=>"private_spec.rb:1", "input"=>[17], "expected"=>true, "positive"=>false, "actual"=>777}
    ])
    adapter = RailsFormal::GenOpencode.new
    captured = nil
    adapter.define_singleton_method(:invoke) { |text| captured = text; "" }
    assert_raises(ArgumentError) { adapter.propose(data) }
    assert_includes captured, "rule(17) == false"
    refute_includes captured, "777"
  end
  def test_reproposal_is_bounded_and_only_for_live_inference
    app = RailsFormal::GenApp
    attempts = 0
    result = app.infer_with_checks("opencode") do
      attempts += 1
      raise RailsFormal::Gen08::InputError.new("invalid_input", "invalid_provider_candidate", 2) if attempts == 1
      {"status"=>"refuted", "reason"=>"expectation_value_mismatch"}
    end
    assert_equal 3, attempts
    assert_equal "refuted", result["status"]
    assert_equal 3, result["attempts"].length
    runs = 0
    app.infer_with_checks(nil) { runs += 1; {"status"=>"refuted"} }
    assert_equal 1, runs
    result = app.infer_with_checks("opencode") { {"status"=>"blocked"} }
    assert_equal 1, result["attempts"].length
  end
end

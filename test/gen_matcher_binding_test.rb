require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenMatcherBindingTest < Minitest::Test
  SRC = <<~RUBY
    RSpec::Matchers.define(:check_value) { |n| match { |x| x<n } }; RSpec::Matchers.define(:check_value) { |n| match { |x| x>n } }
    RSpec::Matchers.define(:near) { |t,d| match { |x| diff=x-t; diff.abs<=d } }
    RSpec.describe "binding" do
      it { expect(4).to check_value(3) }
      it { expect(1).not_to check_value(3) }
      it { expect(-3).to near(-1,2) }
    end
  RUBY

  def test_static_batches
    check_attempts("x < n", "static_predicate_check") do |scan|
      RailsFormal::GenPredicateBridge.audit_static(scan, scan.proofs, {}, [], Dir.tmpdir, 0)
    end
  end

  def test_magnitude_batches
    check_attempts("(x-n).abs < 4", "magnitude_check") do |scan|
      RailsFormal::GenMagnitudePredicate.audit(scan.proofs, [], Dir.tmpdir)
    end
  end

  def test_observed_batches
    check_attempts("x < n", "predicate_check", observed: true) do |scan, checks|
      RailsFormal::GenPredicateBridge.audit(scan, checks, [], Dir.tmpdir, 0)
    end
  end

  def test_universal_batches
    check_attempts("x < n", "universal_check", observed: true) do |scan, checks|
      RailsFormal::GenPredicateBridge.audit_universal(scan, checks, [], Dir.tmpdir, 0)
    end
  end

  def check_attempts(expr, field, observed: false)
    source = 17.times.map do |i|
      "RSpec::Matchers.define(:threshold_#{i}) { |n| match { |x| #{expr} } }"
    end.join("\n")
    scan = RailsFormal::GenSourceAudit.new
    scan.scan(source, "batch.rb")
    assert_equal 17, scan.proofs.size
    scan.proofs.each { |entry,| entry["status"] = "proved" }

    checks = scan.proofs.map do |entry,|
      [{"proof_index" => entry.fetch("proof_index"), "method" => entry.fetch("method"),
        "inputs" => [0, 1], "instance_check" => "proved"}, nil]
    end
    calls = []
    verifier = lambda do |_dir, filename, statement|
      calls << [filename, statement]
      { "status" => calls.length == 1 ? "unknown" : "proved", "file" => filename }
    end
    audit = RailsFormal::GenAudit
    original = audit.method(:verify)
    begin
      audit.define_singleton_method(:verify, verifier)
      results = yield scan, checks
    ensure
      audit.define_singleton_method(:verify, original)
    end
    assert_equal 17, calls.length
    assert_equal 17, calls.map(&:first).uniq.length
    assert_equal 17, calls.map(&:last).uniq.length
    expected = ["unknown"] + ["proved"] * 16
    assert_equal expected, results.map { |proof| proof.fetch("status") }
    assert_equal expected, (observed ? checks : scan.proofs).map { |entry,| entry.fetch(field) }
  end

  def test_static_unobserved_predicates
    source = <<~RUBY
      RSpec::Matchers.define(:limit_gate) do |n|
        match { |x| x < n }
        match_when_negated { |x| x <= n }
      end
      raise "must not execute"
    RUBY

    scan = RailsFormal::GenSourceAudit.new
    scan.scan(source, "unseen.rb")
    assert_equal 2, scan.proofs.size

    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(scan, dir)

      rows = scan.proofs.map(&:first)
      rows.each do |row|
        assert_equal "proved", row["static_predicate_check"]
        assert_equal "unknown", row["dispatch"]
      end
      assert_equal %w[lt le], rows.map { |row| row.dig("static_predicate", "op") }
      certificates = rows.map { |row| row["static_predicate_certificate"] }
      refute_equal certificates[0], certificates[1]
      assert_includes File.read(File.join(dir, certificates[0])), "theorem predicateUniversal0"
      assert_includes File.read(File.join(dir, certificates[1])), "theorem predicateUniversal1"

      scan.matcher_nodes.clear
      RailsFormal::GenAudit.source_proof(scan, dir)

      rows.each do |row|
        assert_equal "unknown", row["static_predicate_check"]
        refute row.key?("static_predicate")
        refute row.key?("static_predicate_certificate")
      end
    end
  end

  def test_universal_predicate
    Dir.mktmpdir do |root|
      Dir.mkdir(File.join(root, "spec"))
      File.write(File.join(root, "spec", "predicate_spec.rb"), <<~RUBY)
        RSpec::Matchers.define(:below_shifted) do |n, limit|
          match { |x| -(x - n) <= limit }
        end
        RSpec.describe "predicate bridge" do
          it { expect(0).to below_shifted(2, 2) }
        end
      RUBY
      out = File.join(root, "out")
      capture_io do
        assert_equal 0, RailsFormal::GenAudit.run(["--app", root, "--runtime", "--out", out])
      end

      doc = JSON.parse(File.binread(File.join(out, "audit.json")))
      events = doc["runtime"]["events"]
      body = events.find { |event| event["kind"] == "matcher_body" }
      assert_equal "proved", body["universal_check"]
      universal_file = body["universal_certificate"]
      assert_includes File.read(File.join(out, universal_file)), "theorem predicateUniversal0"
      assert_equal 2, body.dig("universal_predicate", "args", -1, "index")

      scan = RailsFormal::GenSourceAudit.new
      scan.scan(File.binread(File.join(root, "spec", "predicate_spec.rb")), "spec/predicate_spec.rb")
      entry = scan.proofs.first.first
      refute_nil entry

      mutated = Marshal.load(Marshal.dump(body["universal_predicate"]))
      mutated["args"][-1] = { "op" => "const", "value" => 2 }
      original = File.read(File.join(out, "translation0.lean"), encoding: "UTF-8")
      regenerated = RailsFormal::GenPredicateBridge.universal_theorem(entry, mutated)
      refute_nil regenerated
      assert_equal "unknown", RailsFormal::GenAudit.verify(out, "mutated.lean", original + "\n" + regenerated + "\n")["status"]

      mutated_capture = Marshal.load(Marshal.dump(body["universal_predicate"]))
      mutated_capture["args"][-1] = { "op" => "capture", "index" => 99 }
      assert_nil RailsFormal::GenPredicateBridge.universal_theorem(entry, mutated_capture)

      changed = body.merge("sha256" => "wrong")
      RailsFormal::GenMatcherBinding.bind(scan, doc["runtime"].merge("events" => [changed]))
      assert_equal "unknown", changed["universal_check"]
      refute changed.key?("universal_certificate")
      refute changed.key?("universal_predicate")
    end
  end

  def test_runtime_predicate_bridge
    Dir.mktmpdir do |root|
      Dir.mkdir(File.join(root, "spec"))
      File.write(File.join(root, "spec", "predicate_spec.rb"), <<~RUBY)
        RSpec::Matchers.define(:below_shifted) do |n, limit|
          match { |x| -(x - n) <= limit }
        end
        RSpec.describe "predicate bridge" do
          it { expect(1).to below_shifted(2, 1) }
          it { expect(0).not_to below_shifted(2, 1) }
          it { expect(4).to below_shifted(5, 1) }
        end
      RUBY
      out = File.join(root, "out")
      capture_io do
        assert_equal 0, RailsFormal::GenAudit.run(["--app", root, "--runtime", "--out", out])
      end
      doc = JSON.parse(File.binread(File.join(out, "audit.json")))
      events = doc["runtime"]["events"]
      bodies = events.select { |event| event["kind"] == "matcher_body" }.sort_by { |event| event["example"] }
      assert_equal 3, bodies.size
      assert_equal ["proved"] * 3, bodies.map { |event| event["instance_check"] }
      assert_equal ["proved"] * 3, bodies.map { |event| event["predicate_check"] }
      assert bodies.all? { |event| event["predicate"]["op"] == "le" }
      assert_equal 2, bodies.map { |event| event["predicate_certificate"] }.uniq.size
      bodies.map { |event| event["predicate_certificate"] }.uniq.each do |filename|
        assert_includes File.read(File.join(out, filename)), "theorem predicateBridge0"
      end

      scan = RailsFormal::GenSourceAudit.new
      scan.scan(File.binread(File.join(root, "spec", "predicate_spec.rb")), "spec/predicate_spec.rb")
      changed = bodies.first.merge("sha256" => "wrong")
      RailsFormal::GenMatcherBinding.bind(scan, doc["runtime"].merge("events" => [changed]))
      assert_equal "unknown", changed["predicate_check"]
      refute changed.key?("predicate_certificate")
      refute changed.key?("predicate")
    end
  end

  def test_real_selection
    Dir.mktmpdir do |root|
      Dir.mkdir(File.join(root,"spec"))
      File.write(File.join(root,"spec","binding_spec.rb"),SRC)
      out = File.join(root,"out")
      capture_io { assert_equal 0,RailsFormal::GenAudit.run(["--app",root,"--runtime","--out",out]) }
      doc = JSON.parse(File.binread(File.join(out,"audit.json")))
      bodies = doc["runtime"]["events"].select { |e| e["kind"] == "matcher_body" }.sort_by { |e| e["example"] }
      assert_equal 3,bodies.size
      assert_equal [1,1,2],bodies.map { |e| e["proof_index"] }
      assert_equal [true,false,true],bodies.map { |e| e["result"] }
      assert_equal ["proved"]*3,bodies.map { |e| e["instance_check"] }
      assert_equal ["unknown"]*3,bodies.map { |e| e["semantics"] }
      assert_equal "unknown",doc["whole_program"]
      scan = RailsFormal::GenSourceAudit.new
      scan.scan(File.binread(File.join(root,"spec","binding_spec.rb")),"spec/binding_spec.rb")
      %w[sha256 iseq_digest location path matcher_name method].each do |key|
        changed = bodies.first.merge(key=>"wrong")
        assert_empty RailsFormal::GenMatcherBinding.bind(scan,doc["runtime"].merge("events"=>[changed]))
        assert_equal "unknown",changed["binding"]
        refute changed.key?("instance_certificate")
      end
      changed = bodies.first.merge("result"=>false)
      RailsFormal::GenAudit.source_proof(scan,out,doc["runtime"].merge("events"=>[changed]))
      assert_equal "unknown",changed["instance_check"]
      assert_equal "proved",scan.proofs[1].first["status"]
    end
  end
  def test_observed_input_filter
    pos = {"proof_index" => 2, "method" => "matches?", "arity" => 2}
    neg = pos.merge("proof_index" => 3, "method" => "does_not_match?")
    hit = pos.merge("instance_check" => "proved", "inputs" => [6, 1])
    events = [
      hit.merge("instance_check" => "unknown"),
      hit.merge("proof_index" => 3),
      hit.merge("method" => neg["method"]),
      hit.merge("inputs" => [1]),
      hit.merge("inputs" => [1, "2"]),
      hit.merge("inputs" => [1 << 256, 2])
    ]
    generator = RailsFormal::GenDecisionPredicate
    assert_empty generator.observed_inputs({2 => events}, pos, neg)
    observations = {2 => events + [hit, hit], 3 => [neg.merge("inputs" => [-4, -3], "instance_check" => "proved")]}
    inputs = generator.observed_inputs(observations, pos, neg)
    assert_equal [[6, 1], [-4, -3]], inputs
    refute_same hit["inputs"], inputs.first
  end

  def test_observed_counterexample
    Dir.mktmpdir do |root|
      Dir.mkdir(File.join(root, "spec"))
      File.write(File.join(root, "spec", "negative_spec.rb"), <<~RUBY)
        RSpec::Matchers.define(:scaled_limit) do |n|
          match { |x| x * 2 <= n * 5 + 7 }
          match_when_negated { |x| x * 2 >= n * 5 + 7 }
        end
        RSpec.describe("scaled limit") { it { expect(6).not_to scaled_limit(1) } }
      RUBY

      spec_path = File.join(root, "spec", "negative_spec.rb")
      doc, code = RailsFormal::GenRuntime.execute(root, File.join(root, "spec"), audit: true)
      assert_equal 0, code

      scan = RailsFormal::GenSourceAudit.new
      scan.scan(File.binread(spec_path), "spec/negative_spec.rb")
      assert_equal %w[matches? does_not_match?], scan.proofs.map { |row| row.first["method"] }

      trees = scan.proofs.map { |row| row[1] }
      refute RailsFormal::GenDecisionPredicate.witness_inputs(2, *trees).any? { |x,n| 2*x == 5*n+7 }

      RailsFormal::GenAudit.source_proof(scan, root, doc.merge("exit_code" => code))
      event = doc["events"].find { |e| e["kind"] == "matcher_body" }
      assert_equal "proved", event["instance_check"]

      assert_equal [6, 1], event.fetch("inputs")
      scan.proofs.each do |entry,|
        assert_equal "unknown", entry.fetch("complement_check")
        counterexample = entry.fetch("complement_counterexample")
        assert_equal [6, 1], counterexample.fetch("inputs")
        assert_equal true, counterexample.fetch("result")
        assert_includes File.read(File.join(root, counterexample.fetch("certificate"))), "theorem matcherCounterexample0 "
      end
    end
  end

  def test_explicit_negative_universal
    Dir.mktmpdir do |root|
      Dir.mkdir(File.join(root,"spec"))
      File.write(File.join(root,"spec","negative_spec.rb"),<<~RUBY)
        RSpec::Matchers.define(:custom_negation) do |n|
          match { |x| x < n }
          match_when_negated { |x| x <= n }
        end
        RSpec.describe("custom") { it { expect(1).not_to custom_negation(2) } }
      RUBY
      doc,code = RailsFormal::GenRuntime.execute(root,File.join(root,"spec"),audit:true)
      assert_equal 0,code
      event = doc["events"].find { |e| e["kind"] == "matcher_body" }
      assert_equal "does_not_match?",event["method"]
      scan = RailsFormal::GenSourceAudit.new
      scan.scan(File.binread(File.join(root,"spec","negative_spec.rb")),"spec/negative_spec.rb")
      assert_equal %w[matches? does_not_match?],scan.proofs.map { |row| row.first["method"] }
      RailsFormal::GenAudit.source_proof(scan,root,doc.merge("exit_code"=>code))
      assert_equal "proved", event["instance_check"]
      assert_equal "proved", event["predicate_check"]
      assert_equal "proved", event["universal_check"]
      assert_equal "le", event.dig("predicate", "op")
      universal_predicate = event.fetch("universal_predicate")
      assert_equal "le", universal_predicate["op"]
      assert_equal({ "op" => "capture", "index" => 1 }, universal_predicate["args"].last)
      assert_includes File.read(File.join(root, event.fetch("universal_certificate"))), "theorem predicateUniversal1"
      mutated = universal_predicate.merge("op" => "lt")
      regenerated = RailsFormal::GenPredicateBridge.universal_theorem(scan.proofs[1].first, mutated)
      refute_nil regenerated
      original = File.read(File.join(root, "translation0.lean"), encoding: "UTF-8")
      assert_equal "unknown", RailsFormal::GenAudit.verify(root, "wrong_body.lean", original + "\n" + regenerated + "\n")["status"]
    end
  end

  def test_explicit_negative_body_is_not_the_positive_predicate
    Dir.mktmpdir do |root|
      Dir.mkdir(File.join(root,"spec"))
      File.write(File.join(root,"spec","negative_spec.rb"),<<~RUBY)
        RSpec::Matchers.define(:custom_negation) do
          match { |x| x>0 }
          match_when_negated { |x| x==1 }
        end
        RSpec.describe("custom") { it { expect(1).not_to custom_negation } }
      RUBY
      doc,code = RailsFormal::GenRuntime.execute(root,File.join(root,"spec"),audit:true)
      assert_equal 0,code
      event = doc["events"].find { |e| e["kind"] == "matcher_body" }
      assert_equal "does_not_match?",event["method"]
      assert_equal "unknown",event["instance_check"]
      scan = RailsFormal::GenSourceAudit.new
      scan.scan(File.binread(File.join(root,"spec","negative_spec.rb")),"spec/negative_spec.rb")
      assert_equal %w[matches? does_not_match?],scan.proofs.map { |row| row.first["method"] }
      RailsFormal::GenAudit.source_proof(scan,root,doc.merge("exit_code"=>code))
      assert_equal 1,event["proof_index"]
      assert_equal "proved",event["instance_check"]
    end
  end
end

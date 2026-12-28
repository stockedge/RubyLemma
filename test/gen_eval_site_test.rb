require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

class GenEvalSiteTest < Minitest::Test
  def test_substitution_evidence_limits
    bridge = RailsFormal::GenSubstitution
    rows = [[:sub, "aaa", "a", "b", "baa"]]
    site = { "candidates" => [0] }
    units = [{ "sha256" => Digest::SHA256.hexdigest("baa") }]

    refute_nil bridge.certificate(rows, site, units)
    assert_nil bridge.certificate(rows, { "candidates" => [0], "truncated" => true }, units)
    assert_nil bridge.certificate(rows, site, [{ "sha256" => Digest::SHA256.hexdigest("stale") }])
    assert_nil bridge.certificate([], site, units)
    assert_nil bridge.certificate(rows, { "candidates" => [-1] }, units)
    assert_nil bridge.certificate([[:sub, "a" * 513, "a", "b", "b"]], site, units)
    assert_nil bridge.certificate(Array.new(17) { [:sub, "a", "a", "b", "b"] }, site, units)
  end

  def test_substitution_rejects_effects
    ["touch()", "a = 1; a = 2", "x = 2"].each do |prefix|
      scan = RailsFormal::GenSourceAudit.new
      scan.scan(<<~RUBY, "effect.rb")
        def choose(x)
          #{prefix}
          eval("x TOKEN 2".gsub("TOKEN", x < 3 ? "-" : "+"))
        end
      RUBY
      site = scan.units.first["dynamic"].first
      trace = scan.substitution_rows.fetch(site.object_id)
      builder = scan.substitution_paths.fetch(site.object_id)
      assert_nil builder.build(site, scan.units, trace)
    end
  end

  def test_correlated_substitution_paths
    Dir.mktmpdir do |dir|
      scan = RailsFormal::GenSourceAudit.new
      scan.scan(<<~RUBY, "swap.rb")
        def choose(x, flag)
          template = flag ? "x TOKEN 2" : "x TOKEN 3"
          token = "TOKEN"
          operator = flag ? "-" : "+"
          eval(template.gsub(token, operator))
        end
      RUBY
      site = scan.units.first["dynamic"].first
      trace = scan.substitution_rows.fetch(site.object_id)
      builder = scan.substitution_paths.fetch(site.object_id)

      assert_equal 2, site["candidates"].length
      assert_equal 2, trace.length
      text = builder.build(site, scan.units, trace)
      refute_nil text
      assert_equal 2, text.scan("substitutionImpossible").length
      result = RailsFormal::GenAudit.verify(dir, "ok.lean", text)
      assert_equal "proved", result["status"], result.inspect

      incomplete_site = site.merge(
        "candidates" => site["candidates"].drop(1),
        "candidate_guards" => site["candidate_guards"].drop(1)
      )
      incomplete_trace = trace.drop(1)
      incomplete = builder.build(incomplete_site, scan.units, incomplete_trace)
      refute_nil incomplete
      result = RailsFormal::GenAudit.verify(dir, "incomplete.lean", incomplete)
      assert_equal "unknown", result["status"], result.inspect
    end
  end

  def test_correlated_sub_runtime
    src = <<~'RUBY'
      def adjust(x); template=x < 0 ? "x TOKEN 2" : "x TOKEN 3"; token="TOKEN"; op=x < 0 ? "-" : "+"; eval(template.sub(token,op)); end
      RSpec.describe "correlated substitution runtime" do
        it do
          expect(adjust(-2)).to eq(-4)
          expect(adjust(0)).to eq(3)
        end
      end
    RUBY
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir, "spec"))
      File.write(File.join(dir, "spec", "substitution_spec.rb"), src)
      out = File.join(dir, "out")
      capture_io do
        assert_equal 1, RailsFormal::GenAudit.run(["--app", dir, "--runtime", "--out", out])
      end
      doc = JSON.parse(File.binread(File.join(out, "audit.json")))
      assert_equal "proved", doc.dig("units", 0, "dynamic", 0, "substitution_bytes", "status")
      assert_equal "proved", doc.dig("units", 0, "dynamic", 0, "substitution_paths", "status")

      rows = doc.dig("runtime", "events").select { |event| event["caller"] }
      assert_equal 2, rows.map { |event| event.dig("substitution_observation", "candidate_unit") }.uniq.size
      assert_equal ["observed", "observed"], rows.map { |event| event.dig("substitution_observation", "status") }
    end
  end

  def test_substitution_local_paths
    Dir.mktmpdir do |dir|
      scan = RailsFormal::GenSourceAudit.new
      scan.scan(<<~RUBY, "swap.rb")
        def choose(x, flag)
          template = flag ? "x TOKEN 2" : "x TOKEN 3"
          token = "TOKEN"
          operator = x < 3 ? "-" : "+"
          eval(template.gsub(token, operator))
        end
      RUBY
      site = scan.units.first["dynamic"].first
      trace = scan.substitution_rows.fetch(site.object_id)
      builder = scan.substitution_paths.fetch(site.object_id)

      assert_equal 4, site["candidates"].length
      text = builder.build(site, scan.units, trace)
      refute_nil text
      assert_includes text, "theorem substitutionPath3"
      result = RailsFormal::GenAudit.verify(dir, "ok.lean", text)
      assert_equal "proved", result["status"], result.inspect

      swapped = site.merge("candidates" => site["candidates"].reverse)
      refute_nil RailsFormal::GenSubstitution.certificate(trace, swapped, scan.units)
      wrong = builder.build(swapped, scan.units, trace)
      refute_nil wrong
      result = RailsFormal::GenAudit.verify(dir, "wrong.lean", wrong)
      assert_equal "unknown", result["status"], result.inspect
    end
  end

  def test_local_sub_runtime
    src = <<~'RUBY'
      def adjust(x); template="x TOKEN 2"; token="TOKEN"; op=x < 0 ? "-" : "+"; eval(template.sub(token,op)); end
      RSpec.describe "local substitution runtime" do
        it do
          expect(adjust(-2)).to eq(-4)
          expect(adjust(2)).to eq(4)
        end
      end
    RUBY
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir, "spec"))
      File.write(File.join(dir, "spec", "substitution_spec.rb"), src)
      out = File.join(dir, "out")
      capture_io do
        assert_equal 1, RailsFormal::GenAudit.run(["--app", dir, "--runtime", "--out", out])
      end
      doc = JSON.parse(File.binread(File.join(out, "audit.json")))
      assert_equal "proved", doc.dig("units", 0, "dynamic", 0, "substitution_bytes", "status")
      assert_equal "proved", doc.dig("units", 0, "dynamic", 0, "substitution_paths", "status")

      rows = doc.dig("runtime", "events").select { |event| event["caller"] }
      assert_equal ["observed", "observed"], rows.map { |event| event.dig("substitution_observation", "status") }
      assert_equal 2, rows.map { |event| event.dig("substitution_observation", "candidate_unit") }.uniq.size
    end
  end

  def test_substitution_path_swap
    Dir.mktmpdir do |dir|
      scan = RailsFormal::GenSourceAudit.new
      scan.scan('def choose(x); eval("x TOKEN 2".gsub("TOKEN", x < 3 ? "-" : "+")); end', "swap.rb")
      site = scan.units.first["dynamic"].first
      trace = scan.substitution_rows.fetch(site.object_id)
      builder = scan.substitution_paths.fetch(site.object_id)

      text = builder.build(site, scan.units, trace)
      refute_nil text
      result = RailsFormal::GenAudit.verify(dir, "ok.lean", text)
      assert_equal "proved", result["status"], result.inspect

      swapped = site.merge("candidates" => site["candidates"].reverse)
      refute_nil RailsFormal::GenSubstitution.certificate(trace, swapped, scan.units)
      wrong = builder.build(swapped, scan.units, trace)
      refute_nil wrong
      result = RailsFormal::GenAudit.verify(dir, "wrong.lean", wrong)
      assert_equal "unknown", result["status"], result.inspect
    end
  end

  def test_substitution_bytes
    src = <<~'RUBY'
      def adjust(x); eval("x TOKEN 2".gsub("TOKEN", x < 0 ? "-" : "+")); end
      RSpec.describe "substitution bytes" do
        it do
          expect(adjust(-2)).to eq(-4)
          expect(adjust(2)).to eq(4)
        end
      end
    RUBY
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir, "spec"))
      File.write(File.join(dir, "spec", "substitution_spec.rb"), src)
      out = File.join(dir, "out")
      capture_io do
        assert_equal 1, RailsFormal::GenAudit.run(["--app", dir, "--runtime", "--out", out])
      end
      doc = JSON.parse(File.binread(File.join(out, "audit.json")))
      assert_equal "proved", doc.dig("units", 0, "dynamic", 0, "substitution_bytes", "status")
      assert_equal "proved", doc.dig("units",0,"dynamic",0,"substitution_paths","status")

      rows = doc.dig("runtime", "events").select { |event| event["caller"] }
      assert_equal ["unknown", "unknown"], rows.map { |event| event.dig("candidate_binding", "status") }
      assert_equal ["observed", "observed"], rows.map { |event| event.dig("substitution_observation", "status") }
      assert_equal 2, rows.map { |event| event.dig("substitution_observation", "candidate_unit") }.uniq.size

      text = RailsFormal::GenSubstitution.certificate(
        [[:gsub, "aaa", "a", "b", "baa"]],
        { "candidates" => [0] },
        [{ "sha256" => Digest::SHA256.hexdigest("baa") }]
      )
      refute_nil text
      assert_equal "unknown", RailsFormal::GenAudit.verify(out, "wrong_sub.lean", text)["status"]

      text = RailsFormal::GenSubstitution.certificate(
        [[:sub, "aaa", "a", "b", "baa"]],
        { "candidates" => [0] },
        [{ "sha256" => Digest::SHA256.hexdigest("baa") }]
      )
      refute_nil text
      assert_equal "proved", RailsFormal::GenAudit.verify(out, "sub.lean", text)["status"]
    end
  end

  def test_same_line_identical_source_in_reverse_order
    src = <<~'RUBY'
      def install(flag)
        flag ? eval("def selected(x) = x + 3") : eval("def selected(x) = x + 3")
      end
      RSpec.describe "location" do
        it { install(false); install(true); install(false); expect(selected(4)).to eq(7) }
      end
    RUBY
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","site_spec.rb"),src)
      out = File.join(dir,"out")
      capture_io { assert_equal 1,RailsFormal::GenAudit.run(["--app",dir,"--runtime","--out",out]) }
      doc = JSON.parse(File.binread(File.join(out,"audit.json")))
      rows = doc["runtime"]["events"].select { |e| e["caller"] }
      positions = src.lines[1].enum_for(:scan,/eval/).map { Regexp.last_match.begin(0) }
      assert_equal positions.values_at(1,0,1),rows.map { |e| e.dig("candidate_binding","column") }
      assert_equal [2,1,2],rows.map { |e| e.dig("candidate_binding","candidate_unit") }
      assert_equal ["observed"]*3,rows.map { |e| e.dig("candidate_binding","status") }
      assert_equal ["node_id"]*3,rows.map { |e| e.dig("candidate_binding","attribution") }
      assert_equal 2,rows.map { |e| e.dig("caller","node_id") }.uniq.size
    end
  end
  def test_two_literal_sites_on_one_line
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      src = 'RSpec.describe("sites") { it { eval("def a(x) = x"); eval("def b(x) = x"); expect(b(3)).to eq(3) } }'
      File.write(File.join(dir,"spec","same_spec.rb"),src)
      out = File.join(dir,"out")
      capture_io { assert_equal 0,RailsFormal::GenAudit.run(["--app",dir,"--runtime","--out",out]) }
      report = JSON.parse(File.binread(File.join(out,"audit.json")))
      assert_equal 2,report.dig("runtime","eval_bindings","observed")
      assert_equal [[1],[2]],report["units"].first["dynamic"].map { |d| d["observed_candidates"] }
    end
  end
  def test_legacy_parser_does_not_supply_prism_ids
    return unless RUBY_ENGINE == "ruby" && RUBY_VERSION.start_with?("3.4.")
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      src = 'RSpec.describe("sites") { it { eval("1"); eval("1") } }'
      File.write(File.join(dir,"spec","legacy_spec.rb"),src)
      out = File.join(dir,"out")
      cli = File.expand_path("../tools/spec_workflow.rb",__dir__)
      system({"RUBYOPT"=>"--parser=parse.y"},RbConfig.ruby,cli,"audit-rspec",
             "--app",dir,"--runtime","--out",out,out: File::NULL)
      assert_equal 1,$?.exitstatus
      report = JSON.parse(File.binread(File.join(out,"audit.json")))
      assert_equal({"ambiguous_site"=>2},report.dig("runtime","eval_bindings"))
    end
  end
end

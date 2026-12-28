# frozen_string_literal: true
require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"

require_relative "../lib/rails_formal/gen_trim_replay"

class GenStringCandidatesTest < Minitest::Test
  def scan(source)
    audit = RailsFormal::GenSourceAudit.new
    audit.scan(source,"generator.rb")
    audit
  end

  def test_runtime_trim_binding
    Dir.mktmpdir do |dir|
      spec_dir = File.join(dir, "spec")
      FileUtils.mkdir_p(spec_dir)
      File.write(
        File.join(spec_dir, "x_spec.rb"),
        <<~'RUBY'
          def choose(x, flag)
            eval((flag ? " [x += 3] " : " [x *= 2] ").strip.delete_prefix("[").delete_suffix("]"))
          end

          RSpec.describe do
            it { expect(choose(7, true)).to eq(10) }
          end
        RUBY
      )

      out = File.join(dir, "out")
      capture_io do
        assert_equal 1, RailsFormal::GenAudit.run(["--app", dir, "--out", out, "--runtime"])
      end

      doc = JSON.parse(File.read(File.join(out, "audit.json")))
      site = doc.fetch("units").first.fetch("dynamic").first
      event = doc.fetch("runtime").fetch("events").find do |row|
        row.dig("caller", "method") == "eval" &&
          row.fetch("kind") == "dynamic_compile"
      end
      refute_nil event

      assert_equal "proved", site.dig("trim_paths", "status")
      assert_equal "proved", site.dig("trim_bytecode", "status")
      assert_equal "proved", site.dig("trim_decode", "status")
      assert_equal "proved", site.dig("trim_correspondence", "status")
      assert_equal "proved", site.dig("trim_execution", "model_status")
      assert_equal "proved", site.dig("trim_expectations", 0, "model_status")
      assert_equal "unknown", site.dig("trim_expectations", 0, "dispatch")
      observation = event.fetch("trim_observation")
      assert_equal "observed", observation.fetch("status")
      assert_equal "trimmed_eval_instructions", observation.fetch("scope")
      assert_equal site.fetch("candidates").first, observation.fetch("candidate_unit")
      assert_equal site.dig("trim_chain", "sha256"), observation.fetch("chain_sha256")

      trim_caller = event.fetch("trim_caller")
      assert_equal "observed", trim_caller.fetch("status")
      assert_equal site.dig("trim_decode", "sha256"), trim_caller.fetch("decode_sha256")

      assert_equal %w[matched unobserved], doc.fetch("eval_frame_candidates").map { |r| r["instruction_comparison"] }
      assert_equal "unknown", doc.fetch("whole_program")

      selection = event.fetch("trim_selection")
      assert_equal "matched", selection.fetch("guard_comparison")
      assert_equal "proved", selection.dig("proof", "status")
      assert_equal observation.fetch("candidate_unit"), selection.fetch("candidate_unit")

      source = File.binread(File.join(spec_dir, "x_spec.rb"))
      audit = RailsFormal::GenSourceAudit.new
      audit.scan(source, "spec/x_spec.rb")
      call = audit.units.first.fetch("dynamic").first
      call["trim_chain"] = site.fetch("trim_chain")
      call["trim_bytecode"] = site.fetch("trim_bytecode")
      call["trim_decode"] = site.fetch("trim_decode")
      audit.units.concat(doc.fetch("units").drop(audit.units.size))
      models = doc.fetch("eval_frame_candidates")
      bind = -> { RailsFormal::GenTrimCaller.bind(audit, doc.fetch("runtime"), models) }
      bind.call
      assert_equal observation, event["trim_observation"]

      assert_equal trim_caller, event["trim_caller"]


      guard_frame = event.fetch("guard_frame")
      [ { "flag" => false }, {}, { "flag" => 1 }, { "flag" => true, "extra" => true } ].each do |tests|
        original = guard_frame["tests"]
        guard_frame["tests"] = tests
        bind.call
        assert_equal "unknown", event.fetch("trim_selection").fetch("status")
        refute event.fetch("trim_selection").key?("proof")
        guard_frame["tests"] = original
      end
      bind.call

      [[event.fetch("guard_frame"), "iseq_sha256", "0" * 64],
       [call.fetch("trim_decode"), "sha256", "0" * 64],
       [call.fetch("trim_decode"), "status", "unknown"],
       [call.fetch("trim_bytecode"), "sha256", "0" * 64]].each do |object, key, value|
        saved = object.fetch(key)
        object[key] = value
        bind.call
        refute event.key?("trim_selection"), key
        refute event.key?("trim_caller"), key
        object[key] = saved
        bind.call
        assert_equal trim_caller, event["trim_caller"]
      end

      [[event.fetch("eval_scope"), "raw_instruction_sha256", "0" * 64],
       [event.fetch("caller"), "node_id", 123456],
       [call["trim_chain"], "sha256", "0" * 64],
       [doc.fetch("runtime"), "truncated", true],
       [event, "unit", observation["candidate_unit"]]].each do |object, key, value|
        saved = object.fetch(key)
        object[key] = value
        bind.call
        refute event.key?("trim_caller"), key
        refute event.key?("trim_observation"), key
        object[key] = saved
        bind.call
        assert_equal observation, event["trim_observation"]
      end
      models << models.first.dup
      bind.call
      refute event.key?("trim_observation")
    end
  end

  def test_trim_unicode
    rows = [
      [:chop, "abc\r\n", "", "abc", true],
      [:chop, "a\u3042", "", "a", true],
      [:chomp, "ab\r\n\n", "", "ab", true],
      [:chomp, "abEND", "END", "ab", true],
      [:chomp, "a\r\n", "\n", "a", true],
      [:lstrip, " x", "", "x", true],
      [:rstrip, "y ", "", "y", true],
      [:strip, "\0 z ", "", "z", true],
      [:delete_prefix, "abc", "a", "bc", true],
      [:delete_suffix, "abc", "bc", "a", true]
    ]

    units = rows.map { |row| row[3] }.uniq.map do |output|
      {
        "origin" => "candidate",
        "sha256" => Digest::SHA256.hexdigest(output)
      }
    end

    site = { "candidates" => (0...units.length).to_a }

    Dir.mktmpdir do |dir|
      result = RailsFormal::GenAudit.verify(
        dir,
        "all.lean",
        RailsFormal::GenTrim.certificate(rows, site, units)
      )
      assert_equal "proved", result["status"], result.inspect

      truncated = site.merge("truncated" => true)
      rejected = RailsFormal::GenTrim.certificate(rows, truncated, units)
      assert_nil rejected
    end
  end

  def test_correlated_trim_paths
    source = 'def choose(x,flag); eval((flag ? "Ax += 3" : "Bx *= 2").delete_prefix(flag ? "A" : "B")); end'
    audit = RailsFormal::GenSourceAudit.new
    audit.scan(source, "generator.rb")
    site = audit.units.first.fetch("dynamic").first
    rows = audit.trim_rows.fetch(site.object_id)
    links = audit.trim_links.fetch(site.object_id)

    builder = audit.trim_paths.fetch(site.object_id)
    code = builder.build(site, audit.units, rows, links)
    refute_nil code
    assert_includes code, "theorem trimImpossible"
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenAudit.verify(dir, "trim-paths.lean", code)
      assert_equal "proved", result.fetch("status"), result.inspect

      overlapping = site.merge("candidate_guards" => [[{"flag" => true}], [{"flag" => true}, {"flag" => false}]])
      mutated_code = builder.build(overlapping, audit.units, rows, links)
      refute_nil mutated_code
      mutated = RailsFormal::GenAudit.verify(dir, "trim-paths-overlapping.lean", mutated_code)
      assert_equal "unknown", mutated.fetch("status"), mutated.inspect
    end
  end

  def test_trim_selection_disjunction
    site = {
      "candidates" => [7, 9],
      "candidate_guards" => [
        [{"a" => true}, {"b" => false}],
        [{"a" => false, "b" => true}]
      ]
    }
    tests = {"a" => true, "b" => true}

    Dir.mktmpdir do |dir|
      source = RailsFormal::GenTrimSelection.certificate(site, tests, 7)
      result = RailsFormal::GenAudit.verify(dir, "selection.lean", source)
      assert_equal "proved", result.fetch("status")
    end

    Dir.mktmpdir do |dir|
      source = RailsFormal::GenTrimSelection.certificate(site, tests, 9)
      result = RailsFormal::GenAudit.verify(dir, "selection.lean", source)
      assert_equal "unknown", result.fetch("status")
    end
  end

  def test_trim_branch_boolean
    source = 'def choose(x,flag); x = flag ? x + 4 : x - 4; eval((flag ? " x += 3 " : " x *= 2 ").strip); end'
    audit = RailsFormal::GenSourceAudit.new
    audit.scan(source, "generator.rb")
    site = audit.units.first.fetch("dynamic").first
    builder = audit.trim_branch.fetch(site.object_id)

    object = Object.new
    object.instance_eval(source)
    assert_equal 14, object.choose(7, true)
    assert_equal(-22, object.choose(-7, false))
    assert_equal 7, object.choose(0, true)

    Dir.mktmpdir do |dir|
      equations = {}
      RailsFormal::GenEvalStatic.analyze(audit, nil, dir) do |key, sha, eq|
        equations[sha] = eq
      end

      code = builder.prefix_execution(site, audit.units, audit.trim_rows.fetch(site.object_id), audit.trim_links.fetch(site.object_id), equations)
      refute_nil code
      result = RailsFormal::GenAudit.verify(dir, "trim-branch-execution.lean", code)
      assert_equal "proved", result.fetch("status"), result.inspect
    end
  end

  def test_trim_flow_rejects_unsupported
    snippets = [
      'def choose(x,flag); if x > 0; left = x + 4; else; right = x - 4; end; eval((flag ? " x += 3 " : " x *= 2 ").strip); end',
      'def choose(x,flag); if x > 0; x = x + 4; end; eval((flag ? " x += 3 " : " x *= 2 ").strip); end',
      'def choose(x,flag); if x > 0; x = x + 4; y = x * 2; else; x = x - 4; end; eval((flag ? " x += 3 " : " x *= 2 ").strip); end',
      'def choose(x, flag); if x > 0; x = x + 1; else; x = x - 1; end; eval((flag ? " x += 3 " : " x *= 2 ").strip); x; end'
    ]

    snippets.each do |source|
      audit = RailsFormal::GenSourceAudit.new
      audit.scan(source, "generator.rb")
      site = audit.units.first.fetch("dynamic").first
      builder = audit.trim_flow.fetch(site.object_id)

      assert_nil builder.prefix_execution(
        site,
        audit.units,
        audit.trim_rows.fetch(site.object_id),
        audit.trim_links.fetch(site.object_id),
        Hash.new { flunk "unsupported flow reached candidate execution" }
      )
    end
  end

  def test_trim_merge_rejects_partial_or_effectful_state
    snippets = [
      'def choose(x,flag); y = begin; x += 2; x * 3; rescue; 0; end; eval((flag ? " x += y " : " y -= x ").strip); end',
      'def choose(x,flag); y = begin; x += 2; x * 3; ensure; x -= 1; end; eval((flag ? " x += y " : " y -= x ").strip); end',
      'def choose(x,flag); y = (puts x; x + 4); eval((flag ? " x += y " : " y -= x ").strip); end',
      'def choose(x,flag); y = if x > 0; x += 1; x + 2; end; eval((flag ? " x += y " : " y -= x ").strip); end',
      'def choose(x,flag); y = if x > 0; puts x; x + 2; else; 0; end; eval((flag ? " x += y " : " y -= x ").strip); end',
      'def choose(x,flag); y = if x > 0; z = 1; z; else; x; end; eval((flag ? " x += y " : " y -= x ").strip); end',
      'def choose(x,flag); if x > 0; y += 1; else; y = 2; end; eval((flag ? " x += y " : " y -= x ").strip); end',
      'def choose(x,flag); if x > 0; x += puts(x); end; eval((flag ? " x += 1 " : " x *= 2 ").strip); end',
      'def choose(x,flag); if x > 0; x /= 0; end; eval((flag ? " x += 1 " : " x *= 2 ").strip); end',
      'def choose(x,flag); case; when x > 0; y = x; end; eval((flag ? " x += y " : " y -= x ").strip); end',
      'def choose(x,flag); case; when x > 0; x = 1; when x == 0; puts x; end; eval((flag ? " x += 1 " : " x *= 2 ").strip); end',
      'def choose(x,flag); y = 1 unless x == 0; eval((flag ? " x += y " : " y -= x ").strip); end',
      'def choose(x,flag); unless x < 0; x = 3; else; puts x; end; eval((flag ? " x += 1 " : " x *= 2 ").strip); end',
      'def choose(x,flag); if x < 0; x = 1; elsif x == 0; puts x; else; x = 2; end; eval((flag ? " x += 1 " : " x *= 2 ").strip); end',
      'def choose(x,flag); if x < 0; y = 1; elsif x == 0; y = 2; end; eval((flag ? " x += y " : " y -= x ").strip); end',
      'def choose(x,flag); if x > 0; y = x + 1; end; eval((flag ? " x += y " : " y -= x ").strip); end',
      'def choose(x,flag); if x > 0; x = x + 1; puts x; else; x = 2; end; eval((flag ? " x += 1 " : " x *= 2 ").strip); end'
    ]

    snippets.each do |source|
      audit = RailsFormal::GenSourceAudit.new
      audit.scan(source, "generator.rb")
      site = audit.units.first.fetch("dynamic").first
      builder = audit.trim_merge.fetch(site.object_id)

      assert_nil builder.prefix_execution(
        site,
        audit.units,
        audit.trim_rows.fetch(site.object_id),
        audit.trim_links.fetch(site.object_id),
        Hash.new { flunk "unsupported flow reached candidate execution" }
      )
    end
  end

  def test_trim_merge_case
    source = 'def choose(x,flag); case; when x < 0, x == 3; y = 0 - x; when x < 2; y = 5; else; y = x * 2; end; eval((flag ? " x += y " : " y -= x ").strip); end'
    audit = RailsFormal::GenSourceAudit.new
    audit.scan(source, "generator.rb")
    site = audit.units.first.fetch("dynamic").first
    builder = audit.trim_merge.fetch(site.object_id)

    object = Object.new
    object.instance_eval(source)
    [-2, -1, 0, 1, 2, 3].zip([[0, 4], [0, 2], [5, 5], [6, 4], [6, 2], [0, -6]]).each do |x, expected|
      assert_equal expected[0], object.choose(x, true)
      assert_equal expected[1], object.choose(x, false)
    end

    Dir.mktmpdir do |dir|
      equations = {}
      RailsFormal::GenEvalStatic.analyze(audit, nil, dir) do |key, sha, eq|
        equations[sha] = eq
      end

      code = builder.prefix_execution(
        site,
        audit.units,
        audit.trim_rows.fetch(site.object_id),
        audit.trim_links.fetch(site.object_id),
        equations
      )
      refute_nil code
      result = RailsFormal::GenAudit.verify(dir, "trim-merge-case.lean", code)
      assert_equal "proved", result.fetch("status"), result.inspect

      start = code.index("theorem trimPrefixState")
      mutated_code = code[0...start] + code[start..].sub("(5 : Int)", "(6 : Int)")
      refute_equal code, mutated_code
      assert_equal "unknown",
                   RailsFormal::GenAudit.verify(dir, "tampered-trim-merge-case.lean", mutated_code).fetch("status")
    end
  end

  def test_trim_merge_unless
    source = 'def choose(x,flag); y = x + 2; unless x < 0; y = x * 2; else; y = 0 - x; end; y = y + 3 unless x == 0; eval((flag ? " x += y " : " y -= x ").strip); end'
    audit = RailsFormal::GenSourceAudit.new
    audit.scan(source, "generator.rb")
    site = audit.units.first.fetch("dynamic").first
    builder = audit.trim_merge.fetch(site.object_id)

    object = Object.new
    object.instance_eval(source)
    [-2, -1, 0, 2].zip([[3, 7], [3, 5], [0, 0], [9, 5]]).each do |x, expected|
      assert_equal expected[0], object.choose(x, true)
      assert_equal expected[1], object.choose(x, false)
    end

    Dir.mktmpdir do |dir|
      equations = {}
      RailsFormal::GenEvalStatic.analyze(audit, nil, dir) do |key, sha, eq|
        equations[sha] = eq
      end

      code = builder.prefix_execution(
        site,
        audit.units,
        audit.trim_rows.fetch(site.object_id),
        audit.trim_links.fetch(site.object_id),
        equations
      )
      refute_nil code
      result = RailsFormal::GenAudit.verify(dir, "trim-merge-unless.lean", code)
      assert_equal "proved", result.fetch("status"), result.inspect

      start = code.index("theorem trimPrefixState")
      mutated_code = code[0...start] + code[start..].sub("(3 : Int)", "(4 : Int)")
      refute_equal code, mutated_code
      assert_equal "unknown",
                   RailsFormal::GenAudit.verify(dir, "tampered-trim-merge-unless.lean", mutated_code).fetch("status")
    end
  end

  def test_trim_merge_elsif
    source = 'def choose(x,flag); y = x + 2; if x < 0; if x < -5; y = 0 - x; else; y = 1; end; elsif x == 0; x = 7; else; y = x * 2; end; eval((flag ? " x += y " : " y -= x ").strip); end'
    audit = RailsFormal::GenSourceAudit.new
    audit.scan(source, "generator.rb")
    site = audit.units.first.fetch("dynamic").first
    builder = audit.trim_merge.fetch(site.object_id)

    object = Object.new
    object.instance_eval(source)
    [-6, -5, 0, 2].zip([[0, 12], [-4, 6], [9, -5], [6, 2]]).each do |x, expected|
      assert_equal expected[0], object.choose(x, true)
      assert_equal expected[1], object.choose(x, false)
    end

    Dir.mktmpdir do |dir|
      equations = {}
      RailsFormal::GenEvalStatic.analyze(audit, nil, dir) do |key, sha, eq|
        equations[sha] = eq
      end

      code = builder.prefix_execution(
        site,
        audit.units,
        audit.trim_rows.fetch(site.object_id),
        audit.trim_links.fetch(site.object_id),
        equations
      )
      refute_nil code
      result = RailsFormal::GenAudit.verify(dir, "trim-merge-elsif.lean", code)
      assert_equal "proved", result.fetch("status"), result.inspect

      start = code.index("theorem trimPrefixState")
      mutated_code = code[0...start] + code[start..].sub("(-5 : Int)", "(-6 : Int)")
      refute_equal code, mutated_code
      assert_equal "unknown",
                   RailsFormal::GenAudit.verify(dir, "tampered-trim-merge-elsif.lean", mutated_code).fetch("status")
    end
  end

  def test_trim_merge_compound
    source = 'def choose(x,flag); y = x + 2; if x > 0; x *= 2; y += x; else; y -= 1; end; eval((flag ? " x += y " : " y -= x ").strip); end'
    check_merge_outputs(source, [[-1, 1], [1, 1], [7, 3], [12, 4]])
  end

  def test_trim_merge_value_updates
    source = 'def choose(x,flag); y = if x > 0; x += 2; x * 3; else; x -= 1; x + 4; end; eval((flag ? " x += y " : " y -= x ").strip); end'
    check_merge_outputs(source, [[0, 4], [2, 4], [12, 6], [16, 8]])
  end

  def test_trim_merge_case_updates
    source = 'def choose(x,flag); y = case; when x < 0; x -= 1; x + 4; when x < 1; x += 3; x + 5; else; x *= 2; x + 1; end; eval((flag ? " x += y " : " y -= x ").strip); end'
    check_merge_outputs(source, [[0, 4], [11, 5], [5, 1], [9, 1]])
  end

  def test_trim_merge_compound_assignment_value
    source = 'def choose(x,flag); y = begin; x += 2; x * 3; end; eval((flag ? " x += y " : " y -= x ").strip); end'
    check_merge_outputs(source, [[4, 2], [8, 4], [12, 6], [16, 8]])
  end

  def test_trim_merge_compound_assignment_in_parentheses
    source = 'def choose(x,flag); y = (x -= 1; x + 4); eval((flag ? " x += y " : " y -= x ").strip); end'
    check_merge_outputs(source, [[0, 4], [2, 4], [4, 4], [6, 4]])
  end

  def test_trim_refinement
    rows = [{"inputs"=>[0], "positive"=>true, "expected"=>3}]
    source = "import Std\ndef trimReturn (x : Int) := some (x + 3)\n"
    seen = []
    provider = lambda do |examples, count, feedback|
      assert_equal rows, examples
      assert_equal 1, count
      seen << feedback.dup
      feedback.empty? ? [[3,0]] : [[3,1]]
    end
    Dir.mktmpdir do |dir|
      mod = RailsFormal::GenTrimGeneralization
      result = mod.refine_candidates(rows, 1, 2, provider) do |table, index|
        mod.check_source(rows, source, dir, "trial_#{index}", table, ["a0"])
      end
      assert_equal [[], [[[-1],2,3]]], seen
      assert_equal 1, rows.size
      assert_equal "unknown", result["status"]
      assert_equal "proved", result.dig("examples","status")
      assert_equal "proved", result.dig("universal","status"), result.inspect
      first, last = result.fetch("attempts")
      assert_equal "proved", first.dig("counterexample","proof","status")
      refute_equal first["universal"]["file"], last["universal"]["file"]
      [first["universal"],last["universal"],first["counterexample"]["proof"]].each do |proof|
        assert_equal proof["sha256"], Digest::SHA256.file(File.join(dir,proof["file"])).hexdigest
      end
    end
  end

  def test_trim_refinement_preserves_previous_attempts
    history = []
    provider = lambda do |_,_,feedback|
      history << feedback.dup
      raise ArgumentError, "invalid JSON" if feedback.size == 2
      [[feedback.size, 0]]
    end
    result = RailsFormal::GenTrimGeneralization.refine_candidates([], 1, 3, provider) do |table, i|
      witness = {"inputs"=>[i], "actual"=>i+1, "predicted"=>i, "status"=>"proved",
        "proof"=>{"status"=>"proved", "file"=>"witness_#{i}.lean"}}
      {"coefficients"=>table, "status"=>"unknown", "counterexample"=>witness}
    end
    assert_equal [[], [[[0],1,0]], [[[0],1,0],[[1],2,1]]], history
    assert_equal "proposal_rejected", result["refinement_stop"]
    assert_equal 2, result["attempts"].size
    assert_equal "witness_1.lean", result.dig("counterexample","proof","file")
  end

  def test_trim_refinement_limits
    mod = RailsFormal::GenTrimGeneralization
    witness = {"inputs"=>[2],"actual"=>3,"predicted"=>4,"status"=>"proved","proof"=>{"status"=>"proved"}}
    [[0,witness], [2,witness.merge("proof"=>{"status"=>"unknown"})], [2,witness]].each do |limit, w|
      requests = calls = 0
      provider = ->(*_) { requests += 1; [[4,0]] }
      result = mod.refine_candidates([], 1, limit, provider) do |table,_|
        calls += 1
        {"status"=>"unknown", "counterexample"=>w, "coefficients"=>table}
      end
      assert_equal (limit > 0 && w == witness ? 2 : 1), requests
      assert_equal 1, calls
      assert_equal 1, result["attempts"].size
    end
    capture_io do
      assert_equal 2, RailsFormal::GenAudit.run(["--trim-refinements","1"])
      assert_equal 2, RailsFormal::GenAudit.run(["--trim-provider","opencode","--trim-refinements","4"])
    end
  end

  def test_trim_probe_limits
    seeds = (1..200).map { |n| {"inputs"=>[false,n]} }
    leaf = [[1,1]]
    tree = {"lt"=>[0,-30], "then"=>leaf, "else"=>{"lt"=>[0,300], "then"=>leaf, "else"=>leaf}}
    probes = RailsFormal::GenTrimCounterexample.probes(seeds, {"piecewise"=>[tree,leaf]})
    assert_equal 96, probes.size
    assert_equal probes, probes.uniq
    assert_includes probes, [true,1]
    [-31,-30,-29,299,300,301].each { |v| assert_includes probes, [false,v] }
  end

  def test_trim_counterexample_rejects_unconfirmed_output
    source = <<~LEAN
      import Std
      def trimReturn (x : Int) := some x
      def trimPrediction (x : Int) := x
      #eval IO.println "TRIM 0 7 9"
    LEAN
    rows = [{"inputs"=>[7]}]
    Dir.mktmpdir do |dir|
      check = RailsFormal::GenTrimCounterexample.find(rows, [], source, dir, "forged", ["a0"])
      assert_equal "unknown", check.dig("proof","status")
      refute check.key?("inputs")
    end
  end

  def test_trim_counterexample_search
    rows = [{"inputs"=>[7,false]}]
    source = <<~LEAN
      import Std
      def trimReturn (flag : Bool) (x : Int) : Option Int := some (if flag then x-10 else x)
      def trimPrediction (x : Int) (_flag : Bool) := x
    LEAN
    Dir.mktmpdir do |dir|
      search = RailsFormal::GenTrimCounterexample
      found = search.find(rows, [], source, dir, "flag", ["a1","a0"])
      assert_equal "proved", found.dig("proof","status"), found.inspect
      assert_equal [7,true], found["inputs"]
      assert_equal [-3,7], found.values_at("actual","predicted")
      same = search.find(rows, [], source.sub("x-10","x"), dir, "equal", ["a1","a0"])
      assert_equal "unknown", same["status"]
      refute same.key?("inputs")
    end
  end

  def test_piecewise_tree_validation
    leaf = [[1,1]]
    branch = {"lt"=>[0,-2], "then"=>leaf, "else"=>[[0,0]]}
    compile = lambda do |tree|
      RailsFormal::GenTrimGeneralization.piecewise_terms({"piecewise"=>[tree,leaf]}, [0], [1])
    end
    tree = 8.times.reduce(leaf) { |node,_| branch.merge("then"=>node) }
    assert_includes compile.call(tree).first, "a1 < (-2 : Int)"
    assert_nil compile.call(branch.merge("then"=>tree))
    assert_nil compile.call(branch.merge("else"=>[]))
    assert_nil compile.call(branch.merge("unexpected"=>true))
    [[-1,1],[1,1],[0,2**256],[0,1.5],[0,"0"],[0]].each do |condition|
      assert_nil compile.call(branch.merge("lt"=>condition))
    end
  end

  def test_trim_piecewise_boundary
    Dir.mktmpdir do |dir|
      File.write(File.join(dir, "boundary_spec.rb"), <<~'SPEC')
        def price(x)
          eval((x < 2 ? " x += 3 " : " x *= 2 ").strip)
        end
        RSpec.describe do
          it { expect(price(1)).to eq(4) }
          it { expect(price(3)).to eq(6) }
        end
      SPEC
      file = File.join(dir, "candidate.json")
      tree = {"lt"=>[0,2], "then"=>[[1,1],[3,0]], "else"=>[[2,1]]}
      File.write(file, JSON.generate("piecewise"=>[tree]))
      out = File.join(dir, "out")
      capture_io { assert_equal 1, RailsFormal::GenAudit.run(["--app",dir,"--out",out,"--trim-candidate",file]) }
      site = JSON.parse(File.read(File.join(out, "audit.json")))["units"].first["dynamic"].first
      result = site.fetch("trim_generalization")
      assert_equal "proved", result.dig("examples","status"), result.inspect
      assert_equal "proved", result.dig("universal","status"), result.inspect
      source = File.read(File.join(out,site["trim_execution"]["file"]), encoding:"UTF-8")
      # At x=2 the shifted threshold predicts 5 instead of 4.
      shifted = {"piecewise"=>[tree.merge("lt"=>[0,3])]}
      bad = RailsFormal::GenTrimGeneralization.check_source(site["trim_expectations"], source,
        dir, "shift", shifted, ["a0"], correspondence: [1,2])
      assert_equal "proved", bad.dig("examples","status")
      witness = bad.fetch("counterexample")
      assert_equal "proved", witness.dig("proof","status"), witness.inspect
      assert_equal [[2],4,5], witness.values_at("inputs","actual","predicted")
      refute result.key?("counterexample")
      assert_equal "unknown", bad.dig("universal","status")
    end
  end

  def test_trim_polynomial_table_with_eval_and_branching
    Dir.mktmpdir do |dir|
      File.write(File.join(dir, "sample_spec.rb"), <<~'SPEC')
        def adjust(x,y,flag)
          eval((flag ? " x *= x " : " x *= y ").strip)
        end

        RSpec.describe do
          it { expect(adjust(2,3,true)).to eq(4) }
          it { expect(adjust(2,3,false)).to eq(6) }
          it { expect(adjust(-2,5,true)).to eq(4) }
          it { expect(adjust(-2,5,false)).to eq(-10) }
        end
      SPEC

      out = File.join(dir, "out")
      file = File.join(dir, "candidate.json")
      File.write(file, JSON.generate("polynomial"=>[[[1,1,1]],[[1,2,0]]]))

      capture_io do
        assert_equal 1, RailsFormal::GenAudit.run([
          "--app", dir,
          "--out", out,
          "--trim-candidate", file
        ])
      end

      site = JSON.parse(File.read(File.join(out, "audit.json")))["units"].first["dynamic"].first
      result = site.fetch("trim_generalization")
      assert_equal "proved", result.dig("examples", "status"), result.inspect
      assert_equal "proved", result.dig("universal", "status"), result.inspect
      assert_equal "unknown", result["status"]
      source = File.read(File.join(out, site["trim_execution"]["file"]), encoding: "UTF-8")
      # All sampled x are +/-2. A constant 4 cannot replace x*x for other x.
      bad = {"polynomial"=>[[[1,1,1]],[[4,0,0]]]}
      check = RailsFormal::GenTrimGeneralization.check_source(site["trim_expectations"], source,
        dir, "constant", bad, ["a2","a0","a1"])
      assert_equal "proved", check.dig("examples","status")
      assert_equal "unknown", check.dig("universal","status")
    end
  end

  def test_polynomial_shape_and_limits
    rules = RailsFormal::GenTrimGeneralization
    valid = [[-2,8,8],[3,0,0]]
    assert rules.polynomial_terms({"polynomial"=>[valid]}, [], [0,1])
    assert rules.polynomial_terms({"polynomial"=>[[[1,0,1]]*64]}, [], [0,1])
    [[], [[2,1]], [[1,0,-1]], [[1,9,8]], [["1",0,0]], [[1,0,0]]*65,
     [[2**256,0,0]], [[1,1.5,0]]].each do |terms|
      assert_nil rules.polynomial_terms({"polynomial"=>[terms]}, [], [0,1])
    end
    assert_nil rules.polynomial_terms({"polynomial"=>[valid]}, [2], [0,1])
    assert_nil rules.polynomial_terms({"polynomial"=>[valid],"code"=>"unused"}, [], [0,1])
  end

  def test_trim_candidate_rejections
    rows = [{"inputs"=>[2,true], "positive"=>true, "expected"=>5}]
    proposals = [nil, [[0,2]], [[0,2],[3]], [[0,2],[3,"1"]], [[0,2],[3,2**256]]]
    Dir.mktmpdir do |dir|
      proposals.each do |table|
        result = RailsFormal::GenTrimGeneralization.check_source(rows, "", dir, "invalid", table, ["a1","a0"])
        assert_equal "invalid_coefficients", result["reason"]
        assert_equal "unknown", result["status"]
      end
      assert_empty Dir.children(dir)
    end
  end

  def test_trim_generalization
    Dir.mktmpdir do |dir|
      File.write(File.join(dir, "sample_spec.rb"), <<~'SPEC')
        def adjust(x,flag)
          eval((flag ? " x += 3 " : " x *= 2 ").strip)
        end
        RSpec.describe do
          it { expect(adjust(2,true)).to eq(5) }
          it { expect(adjust(2,false)).to eq(4) }
          it { expect(adjust(-1,false)).not_to eq(0) }
        end
      SPEC
      out = File.join(dir, "out")
      file = File.join(dir, "candidate.json")
      File.write(file, JSON.generate([[0,2],[3,1]]))
      capture_io { assert_equal 1, RailsFormal::GenAudit.run(["--app", dir, "--out", out, "--trim-candidate", file]) }
      site = JSON.parse(File.read(File.join(out, "audit.json")))["units"].first["dynamic"].first
      result = site.fetch("trim_generalization")
      assert_equal "proved", result.dig("examples", "status"), result.inspect
      assert_equal "proved", result.dig("universal", "status"), result.inspect
      assert_equal "unknown", result["status"]
      source = File.read(File.join(out, site["trim_execution"]["file"]), encoding: "UTF-8")
      # Constant 5 agrees with the only true example but fails at x = 0.
      rows = site["trim_expectations"]
      candidate = [[0,2],[5,0]]
      check = RailsFormal::GenTrimGeneralization.check_source(rows, source, dir, "bad", candidate, ["a1","a0"])
      assert_equal "proved", check.dig("examples", "status")
      assert_equal "unknown", check.dig("universal", "status")
    end
  end

  def test_trim_it_behaves_like_shared_examples
    audit = scan(<<~'SPEC')
      def f(n); n; end
      RSpec.shared_examples "identity" do |input, expected|
        it { expect(f(input)).to eq(expected) }
      end

      RSpec.describe do
        it_behaves_like "identity", 3, 3
        it_behaves_like "identity", -2, -2
      end
    SPEC

    rows = audit.trim_examples.values.flatten
    assert_equal [[[3], 3], [[-2], -2]],
      rows.map { |row| row.values_at("inputs", "expected") }
  end

  def test_trim_cyclic_shared_example_inclusion_terminates
    audit = scan(<<~'SPEC')
      def f(x); x; end

      RSpec.shared_examples :cycle_a do
        it { expect(f(1)).to eq(1) }
        include_examples :cycle_b
      end

      RSpec.shared_examples :cycle_b do
        include_examples :cycle_a
        it { expect(f(2)).to eq(2) }
      end

      RSpec.describe do
        include_examples :cycle_a
      end
    SPEC

    rows = audit.trim_examples.values.flatten
    assert_empty rows
  end

  def test_trim_diamond_shared_example_inclusion_preserves_row_order
    audit = scan(<<~'SPEC')
      def f(x); x; end

      RSpec.shared_examples :base do
        it { expect(f(1)).to eq(1) }
      end

      RSpec.shared_examples :left do
        include_examples :base
        it { expect(f(2)).to eq(2) }
      end

      RSpec.shared_examples :right do
        include_examples :base
        it { expect(f(3)).to eq(3) }
      end

      RSpec.shared_examples :top do
        include_examples :left
        include_examples :right
      end

      RSpec.describe do
        include_examples :top
      end
    SPEC

    rows = audit.trim_examples.values.flatten
    assert_equal [[[1], 1], [[2], 2], [[1], 1], [[3], 3]],
      rows.map { |row| row.values_at("inputs", "expected") }
  end

  def test_trim_shared_limits_are_atomic
    [16,17].each do |depth|
      chain = (1...depth).map { |n| "RSpec.shared_examples(:s#{n}) { include_examples :s#{n+1} }" }
      chain << "RSpec.shared_examples(:s#{depth}) { it { expect(f(1)).to eq(1) } }"
      source = "def f(x); x; end\n" + chain.join("\n") + "\nRSpec.describe { include_examples :s1 }"
      assert_equal (depth == 16 ? 1 : 0), scan(source).trim_examples.values.flatten.size
    end
    [255,256].each do |count|
      audit = scan(<<~SPEC)
        def f(x); x; end
        RSpec.shared_examples(:leaf) { it { expect(f(1)).to eq(1) } }
        RSpec.shared_examples(:root) { #{"include_examples :leaf; " * count} }
        RSpec.describe do
          include_examples :root
          it { expect(f(2)).to eq(2) }
        end
      SPEC
      rows = audit.trim_examples.values.flatten
      assert_equal (count == 255 ? 256 : 1), rows.size
      assert_equal [2], rows.last["inputs"]
    end
  end

  def test_trim_before_short_circuit
    audit = scan(<<~'SPEC')
      def f(x,y,z,flag); x; end
      RSpec.describe do
        before do
          @x = 0 || raise
          @y = (false and missing) || -3
          @z = (7 && 2) + 4
          @flag = (!0 or not false)
        end
        it { expect(f(@x,@y,@z,@flag)).to eq(0) }
      end
    SPEC
    rows = audit.trim_examples.values.flatten
    assert_equal [[0,-3,6,true]], rows.map { |row| row["inputs"] }
    assert_equal [[0,"||",nil,0],[false,"&&",nil,false],[false,"||",-3,-3],[7,"&&",2,2],
      [0,"!",nil,false],[false,"!",nil,true],[false,"||",true,true]], rows.first["hook_logic"]
  end

  def test_trim_runtime_short_circuit
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir,"spec"))
      File.write(File.join(dir,"spec","logic_spec.rb"), <<~'SPEC')
        def compute(x)
          eval((x < 0 ? " x += 3 " : " x *= 2 ").strip)
        end
        RSpec.describe do
          before do
            @x = (!false && 0) || raise
            @x += 1 if false && raise
            @x -= 1 unless 0 || raise
          end
          it { expect(compute(@x)).to eq(0) }
          context "lazy writes" do
            before do
              @x ||= raise
              @x &&= -5
              @y = nil
              @y &&= raise
              @y ||= @x
            end
            it { expect(compute(@y)).to eq(-2) }
          end
        end
      SPEC
      out = File.join(dir,"out")
      capture_io { assert_equal 1, RailsFormal::GenAudit.run(["--app",dir,"--out",out,"--runtime"]) }
      doc = JSON.parse(File.read(File.join(out,"audit.json")))
      assert_equal 0, doc.dig("runtime","exit_code")
      row = doc["units"].first["dynamic"].first.fetch("trim_expectations").first
      assert_equal [0], row["inputs"]
      assert_equal 5, row.fetch("hook_logic").size
      assert_equal "proved", row["model_status"], row.inspect
      lazy = doc["units"].first["dynamic"].first.fetch("trim_expectations").fetch(1)
      assert_equal ["@y"], lazy["hook_inputs"]
      assert_equal ({"@x"=>-5, "@y"=>-5}), lazy["hook_final"]
      assert_equal 4, lazy["hook_events"].count { |_,_,value| !value.nil? }
      assert_equal [-5], lazy["inputs"]
      assert_equal 9, lazy.fetch("hook_logic").size
      assert_equal "proved", lazy["model_status"], lazy.inspect
      assert_equal "unknown", doc["whole_program"]
    end
  end

  def test_trim_lean_short_circuit
    source = "import Std\ndef trimReturn (x : Int) := some x\n"
    builder = Object.new
    def builder.return_arguments(inputs) = inputs.map(&:to_s)
    row = {"inputs"=>[6], "positive"=>true, "expected"=>6}
    valid = [[0,"||",nil,0], [false,"&&",nil,false], [7,"&&",false,false],
      [false,"||",6,6], [0,"!",nil,false]]
    cases = [valid, [[0,"||",3,0]], [[7,"&&",nil,7]], [[false,"||",6,true]]]
    Dir.mktmpdir do |dir|
      rows = cases.map { |steps| row.merge("hook_logic"=>steps) }
      checks = RailsFormal::GenTrimExamples.check_examples(builder, rows, source, dir, "logic")
      assert_equal %w[proved unknown unknown unknown], checks.map { |r| r["model_status"] }, checks.first.inspect
    end
  end

  def test_trim_before_lazy_write
    audit = scan(<<~'SPEC')
      def f(x,y); x; end
      RSpec.describe do
        before do
          @x = 2
          @x ||= raise
          @y = 0
          @y &&= 4
          @z = nil
          @z ||= 3
          @w = true
          @w &&= 5
          @b = false
          @b &&= raise
        end
        it { expect(f(@x,@y)).to eq(2) }
        it { expect(f(@z,@w)).to eq(3) }
      end
    SPEC
    rows = audit.trim_examples.values.flatten
    assert_equal [[2,4],[3,5]], rows.map { |r| r["inputs"] }
    assert_includes rows.first["hook_logic"], [2,"||",nil,2]
    assert_includes rows.first["hook_logic"], [0,"&&",4,4]
    assert_includes rows.first["hook_logic"], [{"ruby_nil"=>true},"||",3,3]
    assert_includes rows.first["hook_logic"], [true,"&&",5,5]
    assert_includes rows.first["hook_logic"], [false,"&&",nil,false]
    ["@x ||= 3","@x &&= 3","@x = nil; @x ||= missing","@x = 0; @x &&= missing"].each do |expr|
      invalid = scan("def f(x); x; end; RSpec.describe { before { #{expr} }; it { expect(f(@x)).to eq(3) } }")
      assert_empty invalid.trim_examples, expr
    end
  end

  def test_trim_before_explicit_nil
    audit = scan(<<~'SPEC')
      def f(x,y,z); x; end
      RSpec.describe do
        let(:absent) { nil }
        before do
          @x = nil || 3
          @y = !absent
          @z = (false || nil) && raise
          @x += 9 if @z
          @flag = @z.nil? && (@z == nil) && (false != nil)
        end
        it { expect(f(@x,@y,@flag)).to eq(3) }
        it { expect(f(@z,true,true)).to eq(3) }
      end
    SPEC
    rows = audit.trim_examples.values.flatten
    assert_equal [[3,true,true]], rows.map { |r| r["inputs"] }
    tag = {"ruby_nil"=>true}
    assert_includes rows.first["hook_logic"], [false,"||",tag,tag]
    assert_includes rows.first["hook_logic"], [tag,"&&",nil,tag]
  end

  def test_trim_source_replay_requires_examples_and_valid_files
    Dir.mktmpdir do |dir|
      audit = RailsFormal::GenSourceAudit.new
      assert_equal "no_examples", RailsFormal::GenTrimReplay.check(dir, audit)["reason"]
      FileUtils.mkdir_p(File.join(dir, "vendor"))
      File.binwrite(File.join(dir, "vendor", "skip.rb"), "def (")
      assert_equal "no_examples", RailsFormal::GenTrimReplay.check(dir, audit)["reason"]
      File.binwrite(File.join(dir, "broken.rb"), "def (")
      audit.scan("def (", "broken.rb")
      assert_equal "parse_failed", RailsFormal::GenTrimReplay.check(dir, audit)["reason"]
    end
  end

  def test_trim_source_replay
    Dir.mktmpdir do |dir|
      app = "class Example\n  def value(x)\n    x\n  end\nend\n"
      spec = "RSpec.describe Example do\n  before { @x = 1 }\n  it { expect(Example.new.value(@x)).to eq(1) }\nend\n"
      File.binwrite(File.join(dir, "app.rb"), app)
      File.binwrite(File.join(dir, "spec.rb"), spec)

      audit = RailsFormal::GenSourceAudit.new
      audit.scan(app, "app.rb")
      audit.scan(spec, "spec.rb")
      assert_equal "matched", RailsFormal::GenTrimReplay.check(dir, audit)["status"]

      row = audit.trim_examples.values.flatten.fetch(0)
      original = row.dup
      row.merge!("inputs"=>[2], "expected"=>2, "hook_final"=>{"@x"=>2},
                 "hook_events"=>[["@x",nil,2]], "hook_sources"=>[["scalar",2]])
      assert_equal "row_mismatch", RailsFormal::GenTrimReplay.check(dir, audit)["reason"]
      row.replace(original)
      File.binwrite(File.join(dir, "spec.rb"), spec.gsub("\n", "\r\n"))
      assert_equal "source_changed", RailsFormal::GenTrimReplay.check(dir, audit)["reason"]
      File.binwrite(File.join(dir, "spec.rb"), spec)
      File.binwrite(File.join(dir, "other.rb"), app)
      assert_equal "source_set_changed", RailsFormal::GenTrimReplay.check(dir, audit)["reason"]
      File.delete(File.join(dir, "other.rb"))
      assert_equal "matched", RailsFormal::GenTrimReplay.check(dir, audit)["status"]
      audit.trim_examples.clear
      assert_equal "row_mismatch", RailsFormal::GenTrimReplay.check(dir, audit)["reason"]
    end
  end

  def test_trim_lean_order
    source = "import Std\ndef trimReturn (x : Int) := some x\n"
    builder = Object.new
    def builder.return_arguments(inputs) = inputs.map(&:to_s)
    audit = scan(<<~'SPEC')
      def f(x); x; end
      RSpec.describe do
        before { @x = 2; @y = @x + 1; @z = @x + 1 }
        it { expect(f(@z)).to eq(3) }
      end
    SPEC
    row = audit.trim_examples.values.flatten.fetch(0)
    assert_equal [2,4], row.fetch("hook_clock")
    later_read = JSON.parse(JSON.generate(row))
    later_read["hook_operands"][0][1][0] = ["read",3]
    later_result = JSON.parse(JSON.generate(row))
    later_result["hook_sources"][1] = ["hook_arithmetic",1]
    rows = [row, later_read, later_result, row.merge("hook_clock"=>[4,2]), row.except("hook_clock"),
            row.merge("hook_clock"=>[2,6]), row.merge("hook_clock"=>[2,-1])]
    Dir.mktmpdir do |dir|
      checks = RailsFormal::GenTrimExamples.check_examples(builder, rows, source, dir, "order")
      assert_equal %w[proved unknown unknown unknown unknown unknown unknown], checks.map { |r| r["model_status"] }
    end
  end

  def test_trim_lean_operands
    source = "import Std\ndef trimReturn (x : Int) := some x\n"
    builder = Object.new
    def builder.return_arguments(inputs) = inputs.map(&:to_s)
    audit = scan(<<~'SPEC')
      def f(x); x; end
      RSpec.describe do
        before { @x = 2; @y = 3; @z = (@x + @y) * 2 }
        it { expect(f(@z)).to eq(10) }
      end
    SPEC
    row = audit.trim_examples.values.flatten.fetch(0)
    rows = [row,
            row.merge("hook_arithmetic"=>[[3,"+",2,5],[5,"*",2,10]]),
            row.merge("hook_arithmetic"=>[[2,"+",3,5],[2,"*",5,10]]),
            row.except("hook_operands")]
    Dir.mktmpdir do |dir|
      checks = RailsFormal::GenTrimExamples.check_examples(builder, rows, source, dir, "operands")
      assert_equal %w[proved unknown unknown unknown], checks.map { |r| r["model_status"] }
    end
  end

  def test_trim_lean_writes
    source = "import Std\ndef trimReturn (x : Int) := some x\n"
    builder = Object.new
    def builder.return_arguments(inputs) = inputs.map(&:to_s)
    audit = scan(<<~'SPEC')
      def f(x); x; end
      RSpec.describe do
        before { @x = 2; @x += 3; @y = @x }
        it { expect(f(@y)).to eq(5) }
      end
    SPEC
    row = audit.trim_examples.values.flatten.fetch(0)
    events = row.fetch("hook_events")
    rows = [row, row.merge("hook_arithmetic"=>[[2,"+",4,6]]),
            row.merge("inputs"=>[6], "expected"=>6, "hook_final"=>{"@x"=>5,"@y"=>6},
                      "hook_events"=>events[0...-1] + [["@y",nil,6]]),
            row.except("hook_sources")]
    Dir.mktmpdir do |dir|
      checks = RailsFormal::GenTrimExamples.check_examples(builder, rows, source, dir, "writes")
      assert_equal %w[proved unknown unknown unknown], checks.map { |r| r["model_status"] }
    end
  end

  def test_trim_lean_store
    source = "import Std\ndef trimReturn (x : Int) := some x\n"
    builder = Object.new
    def builder.return_arguments(inputs) = inputs.map(&:to_s)
    events = [["@x",nil,2],["@x",2,nil],["@x",2,3]]
    row = {"inputs"=>[3], "positive"=>true, "expected"=>3, "hook_events"=>events,
           "hook_sources"=>[["scalar",2],["scalar",3]], "hook_final"=>{"@x"=>3}, "hook_inputs"=>["@x"]}
    rows = [row, row.merge("hook_events"=>[events.first,["@x",3,nil],events.last]),
            row.merge("hook_events"=>[events.first,events[1],["@y",2,3]]),
            row.merge("hook_final"=>{"@x"=>4}), row.merge("inputs"=>[4],"expected"=>4), row.except("hook_events")]
    Dir.mktmpdir do |dir|
      checks = RailsFormal::GenTrimExamples.check_examples(builder, rows, source, dir, "store")
      assert_equal %w[proved unknown unknown unknown unknown unknown], checks.map { |r| r["model_status"] }
    end
  end

  def test_trim_lean_explicit_nil
    source = "import Std\ndef trimReturn (x : Int) := some x\n"
    builder = Object.new
    def builder.return_arguments(inputs) = inputs.map(&:to_s)
    tag = {"ruby_nil"=>true}
    row = {"inputs"=>[3], "positive"=>true, "expected"=>3}
    valid = [[false,"||",tag,tag],[tag,"&&",nil,tag],[tag,"nil?",nil,true],
             [tag,"!",nil,true],[false,"!=",tag,true],[tag,"==",tag,true]]
    cases = [valid, [[false,"||",nil,tag]], [[tag,"&&",tag,tag]], [[false,"nil?",nil,true]]]
    Dir.mktmpdir do |dir|
      rows = cases.map { |steps| row.merge("hook_logic"=>steps) }
      checks = RailsFormal::GenTrimExamples.check_examples(builder, rows, source, dir, "nil_logic")
      assert_equal %w[proved unknown unknown unknown], checks.map { |r| r["model_status"] }, checks.first.inspect
    end
  end

  def test_trim_before_required_rhs
    ["true && missing","false || missing","unknown || true","!unknown","nil || missing","unknown.nil?","unknown == nil","@unset || 3"].each do |expr|
      audit = scan("def f(x); x; end; RSpec.describe { before { @x = #{expr} }; it { expect(f(@x)).to eq(3) } }")
      assert_empty audit.trim_examples, expr
    end
  end

  def test_trim_before_branches
    audit = scan(<<~'SPEC')
      def f(x); x; end
      RSpec.describe do
        [-1,0,1].each do |n|
          context "sign" do
            before do
              @x = n
              if @x < 0
                @x *= -1
              elsif @x == 0
                @x = 5
              else
                @x += 2
              end
              @flag = @x >= 3
              @x += 10 unless @flag
              @copy = @flag ? @x : @x - 1
              @copy += 1 if 0
            end
            it { expect(f(@copy)).not_to eq(0) }
          end
        end
      end
    SPEC
    rows = audit.trim_examples.values.flatten
    assert_equal [[11],[6],[4]], rows.map { |row| row["inputs"] }
    assert_equal [0,"<",0,false], rows[1]["hook_conditions"].first
  end

  def test_trim_before_unknown_branch
    audit = scan(<<~'SPEC')
      def f(x); x; end
      RSpec.describe do
        before { @x = 2 }
        context("unknown") { before { @x = 1 if dynamic }; it { expect(f(@x)).to eq(2) } }
        context("unsupported") { before { if true; rejected; end }; it { expect(f(@x)).to eq(2) } }
        context("dead") { before { @x = false ? rejected : 3 }; it { expect(f(@x)).to eq(3) } }
      end
    SPEC
    assert_equal [[3]], audit.trim_examples.values.flatten.map { |r| r["inputs"] }
  end

  def test_trim_before_arithmetic
    audit = scan(<<~'SPEC')
      def f(x); x; end
      RSpec.describe do
        let(:start) { -3 }
        before { @x = (start + 2) * 5; @copy = @x }
        before { @x += 3; @x *= -4; @x -= @copy }
        it { expect(f(@x)).not_to eq(@copy) }
      end
    SPEC
    row = audit.trim_examples.values.flatten.fetch(0)
    assert_equal [[13],-5], row.values_at("inputs","expected")
    assert_equal [[-3,"+",2,-1],[-1,"*",5,-5],[-5,"+",3,-2],[-2,"*",-4,8],[8,"-",-5,13]],
      row["hook_arithmetic"]
  end

  def test_trim_before_lean_conditions
    source = "import Std\ndef trimReturn (x : Int) := some x\n"
    builder = Object.new
    def builder.return_arguments(inputs) = inputs.map(&:to_s)
    comparisons = %w[< <= > >= == !=].zip([false,true,false,true,true,false])
    steps = comparisons.map { |op,result| [-1,op,-1,result] }
    steps.concat([[false,"unless",true,true],[true,"if",true,true]])
    row = {"inputs"=>[6], "positive"=>true, "expected"=>6, "hook_conditions"=>steps}
    Dir.mktmpdir do |dir|
      check = RailsFormal::GenTrimExamples.check_examples(builder, [row], source, dir, "valid").first
      assert_equal "proved", check["model_status"], check.inspect
      steps[0][-1] = true
      forged = RailsFormal::GenTrimExamples.check_examples(builder, [row], source, dir, "forged").first
      assert_equal "unknown", forged["model_status"]
    end
  end

  def test_trim_before_lean_arithmetic
    source = "import Std\ndef trimReturn (x : Int) := some x\n"
    builder = Object.new
    def builder.return_arguments(inputs) = inputs.map(&:to_s)
    row = {"inputs"=>[6], "positive"=>true, "expected"=>6, "hook_arithmetic"=>[[2,"*",3,6]]}
    Dir.mktmpdir do |dir|
      check = RailsFormal::GenTrimExamples.check_examples(builder, [row], source, dir, "valid").first
      assert_equal "proved", check["model_status"], check.inspect
      row["hook_arithmetic"][0][-1] = 7
      forged = RailsFormal::GenTrimExamples.check_examples(builder, [row], source, dir, "forged").first
      assert_equal "unknown", forged["model_status"]
    end
  end

  def test_trim_before_memoized_ivar_is_not_recomputed
    audit = scan(<<~'SPEC')
      def f(x); x; end
      RSpec.describe do
        let(:inc) { @x + 1 }
        before { @x = 1; @first = inc; @x = 3; @last = inc }
        it { expect(f(@last)).to eq(inc) }
      end
    SPEC
    assert_equal [[[2],2]], audit.trim_examples.values.flatten.map { |row| row.values_at("inputs","expected") }
  end

  def test_trim_before_rejects_invalid_math
    ["@x += 1", "@x = false; @x *= 2", "@x = 4 / 2", "@x = (foo; 3)",
     "@x = 1 + unknown", "@x = #{2**255} * 2", "@x = 2; @x **= 3"].each do |body|
      audit = scan("def f(n); n; end; RSpec.describe { before { #{body} }; it { expect(f(@x)).to eq(2) } }")
      assert_empty audit.trim_examples, body
    end
  end

  def test_trim_before_hooks
    audit = scan(<<~'SPEC')
      def f(x,flag); x; end
      RSpec.shared_context(:setup) { |v| before(:each) { @x = v; @copy = @x } }
      RSpec.describe do
        before { @x = 0; @flag = false }
        include_context :setup, -3
        let(:start) { 7 }
        before(:example) { @x = start }
        subject { f(@x,@flag) }
        it { is_expected.not_to eq(@copy) }
        context "child" do
          let(:start) { 8 }
          before { @copy = @x; @x = 9; @flag = true }
          it { is_expected.not_to eq(@copy) }
        end
        it { expect(f(@copy,@flag)).to eq(-3) }
      end
    SPEC
    rows = audit.trim_examples.values.flatten
    assert_equal [[[7,false],-3],[[9,true],8],[[-3,false],-3]], rows.map { |r| r.values_at("inputs","expected") }
    assert_equal [4,2,7,12], rows[1].fetch("before_hooks").map { |h| h["line"] }
  end

  def test_trim_before_runtime_order
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir, "spec"))
      File.write(File.join(dir, "spec", "hooks_spec.rb"), <<~'SPEC')
        def compute(x)
          eval((x < 0 ? " x += 3 " : " x *= 2 ").strip)
        end
        RSpec.describe do
          let(:start) { -2 }
          before { @x = start; @saved = @x }
          it { expect(compute(@saved)).to eq(1) }
          context "override" do
            let(:start) { 4 }
            before(:each) { @x = 9 }
            it { expect(compute(@saved)).to eq(8) }
          end
        end
      SPEC
      out = File.join(dir, "out")
      capture_io { assert_equal 1, RailsFormal::GenAudit.run(["--app",dir,"--out",out,"--runtime"]) }
      doc = JSON.parse(File.read(File.join(out, "audit.json")))
      assert_equal 0, doc.dig("runtime","exit_code")
      rows = doc["units"].first["dynamic"].first.fetch("trim_expectations")
      assert_equal [[-2],[4]], rows.map { |row| row["inputs"] }
      assert_equal %w[proved proved], rows.map { |row| row["model_status"] }
      assert_equal "unknown", doc["whole_program"]
    end
  end

  def test_trim_before_invalidations
    audit = scan(<<~'SPEC')
      def f(x); x; end
      RSpec.describe do
        before { @x = 1 }
        context("unknown") { before { @x = dynamic }; it { expect(f(@x)).to eq(1) } }
        context("scope") { before(:all) { @x = 2 }; it { expect(f(@x)).to eq(1) } }
        context("filter") { before(:each, slow: true) { @x = 3 }; it { expect(f(@x)).to eq(1) } }
        context("prepend") { prepend_before { @x = 3 }; it { expect(f(@x)).to eq(1) } }
        it { @x += 1; expect(f(@x)).to eq(1) }
        it { expect(f(@x)).to eq(1) }
      end
    SPEC
    assert_equal [9], audit.trim_examples.values.flatten.map { |r| r["line"] }
  end

  def test_trim_shared_context
    audit = RailsFormal::GenSourceAudit.new
    audit.scan("class Tax; def value(x); x; end; end", "app/tax.rb")
    audit.scan(<<~'SPEC', "spec/tax_spec.rb")
      RSpec.describe Tax do
        include_context :wrapper, -3
        it { is_expected.to eq(-3) }
        context "override" do
          let(:amount) { 7 }
          it { expect(total).to eq(7) }
        end
        it_behaves_like :matches
      end
    SPEC
    audit.scan('RSpec.shared_examples(:matches) { it { expect(subject).not_to eq(4) } }', "spec/example.rb")
    audit.scan('RSpec.shared_context(:wrapper) { |n| include_context "base", n }', "spec/wrapper.rb")
    base = <<~'SPEC'
      RSpec.shared_context "base" do |value|
        let(:amount) { value }
        let(:service) { described_class.new }
        subject(:total) { service.value(amount) }
      end
    SPEC
    audit.scan(base, "spec/base.rb")
    rows = audit.trim_examples.values.flatten
    assert_equal [[[-3],-3,true],[[7],7,true],[[-3],4,false]],
      rows.map { |r| r.values_at("inputs","expected","positive") }
    assert_equal %w[spec/wrapper.rb spec/base.rb], rows.first.fetch("contexts").map { |r| r["path"] }
    assert_equal Digest::SHA256.hexdigest(base), rows.last["contexts"].last["sha256"]
    audit.scan(base, "spec/duplicate.rb")
    assert_empty audit.trim_examples
  end

  def test_trim_context_table_and_scoping
    audit = scan(<<~'SPEC')
      def f(x); x; end
      RSpec.shared_context(:data) { let(:arg) { 9 } }
      RSpec.describe do
        context "local" do
          shared_context(:data) { |n| let(:arg) { n } }
          [1,-2].each do |x|
            context "row" do
              include_context :data, x
              it { expect(f(arg)).to eq(x) }
            end
          end
        end
        context "global" do
          include_context :data
          it { expect(f(arg)).to eq(9) }
        end
      end
    SPEC
    rows = audit.trim_examples.values.flatten
    assert_equal [[[1],1],[[-2],-2],[[9],9]], rows.map { |r| r.values_at("inputs","expected") }
    assert_equal [5,5,2], rows.map { |r| r.fetch("contexts").first["line"] }
  end

  def test_trim_invalid_contexts_do_not_fall_back_to_parent
    audit = scan(<<~'SPEC')
      def f(x); x; end
      RSpec.shared_context(:a) { include_context :b }
      RSpec.shared_context(:b) { include_context :a }
      RSpec.shared_context(:set) { |x| let(:amount) { x } }
      RSpec.shared_context(:hooks) { before { raise }; let(:amount) { 7 } }
      RSpec.describe do
        let(:amount) { 4 }
        subject { f(amount) }
        context("cycle") { include_context :a; it { is_expected.to eq(4) } }
        context("missing") { include_context :set; it { is_expected.to eq(4) } }
        context("dynamic") { include_context :set, value; it { is_expected.to eq(4) } }
        context("conflict") { include_context :set, 2; let(:amount) { 3 }; it { is_expected.to eq(3) } }
        context("hooks") { include_context :hooks; it { is_expected.to eq(4) } }
        it { is_expected.to eq(4) }
      end
    SPEC
    assert_equal [[4]], audit.trim_examples.values.flatten.map { |r| r["inputs"] }
  end

  def test_trim_shared_chain
    audit = RailsFormal::GenSourceAudit.new
    audit.scan("def f(n); n; end","app/cost.rb")
    files = {
      "spec/cost_spec.rb"=>'RSpec.describe { it_behaves_like :outer, -2, 4 }',
      "spec/outer.rb"=>'RSpec.shared_examples(:outer) { |x,y| context("nested") { include_examples :middle, y, x } }',
      "spec/middle.rb"=>'RSpec.shared_examples(:middle) { |expected,input| it_behaves_like :inner, input, expected }',
      "spec/inner.rb"=>'RSpec.shared_examples(:inner) { |n,want| it { expect(f(n)).not_to eq(want) } }'
    }
    files.each { |path,text| audit.scan(text,path) }
    rows = audit.trim_examples.values.flatten
    assert_equal 1, rows.size
    row = rows.first
    assert_equal [[-2],4,false,"spec/cost_spec.rb","spec/inner.rb"],
      row.values_at("inputs","expected","positive","include_path","spec_path")
    assert_equal files.keys.take(3).map { |path| [path,Digest::SHA256.hexdigest(files[path]),1] },
      row.fetch("include_chain").map { |edge| edge.values_at("path","sha256","line") }
  end

  def test_trim_scoped_shared_examples
    audit = scan(<<~'SPEC')
      def f(x); x; end
      RSpec.shared_examples :sign do |x|
        it { expect(f(x)).to eq(x) }
      end
      RSpec.describe do
        context "local" do
          shared_examples :sign do |x|
            it { expect(f(x)).not_to eq(0) }
          end
          [1,2].each { |v| it_behaves_like :sign, v }
        end
        include_examples :sign, -1
        shared_examples(:cycle) { include_examples :cycle }
        include_examples :cycle
      end
    SPEC
    assert_equal [[[1],false,0],[[2],false,1],[[-1],true,nil]],
      audit.trim_examples.values.flatten.map { |r| r.values_at("inputs","positive","iteration") }
  end

  def test_trim_shared_source_index
    audit = RailsFormal::GenSourceAudit.new
    audit.scan("class Charge; def compute(x); x; end; end","app/charge.rb")
    spec = <<~'SPEC'
      RSpec.describe Charge do
        let(:service) { described_class.new }
        include_examples :identity, -2, -2
        it_behaves_like "identity", 3, 4
        include_examples :identity, 5
        include_examples :identity, unknown, 6
        it_behaves_like "identity", 7, 8 do
          let(:service) { factory }
        end
      end
    SPEC
    audit.scan(spec,"spec/charge_spec.rb")
    assert_empty audit.trim_examples
    shared = <<~'SPEC'
      RSpec.shared_examples :identity do |x,y|
        it { expect(service.compute(x)).to eq(y) }
      end
      RSpec.shared_examples_for "identity" do |x,y|
        subject { service.compute(x) }
        it { is_expected.not_to eq(y) }
      end
    SPEC
    audit.scan(shared,"spec/support.rb")
    rows = audit.trim_examples.values.flatten
    assert_equal [[[-2],-2,true,3,2],[[3],4,false,4,6]],
      rows.map { |r| r.values_at("inputs","expected","positive","include_line","line") }
    assert rows.all? { |r| r["include_path"] == "spec/charge_spec.rb" &&
      r["include_sha256"] == Digest::SHA256.hexdigest(spec) && r["spec_path"] == "spec/support.rb" &&
      r["spec_sha256"] == Digest::SHA256.hexdigest(shared) }
    audit.scan(shared, "spec/duplicate.rb")
    assert_empty audit.trim_examples
  end

  def test_trim_parameterized_examples
    audit = scan(<<~'SPEC')
      def f(x,b); x; end
      RSpec.describe do
        [[-2,false,-2],[3,true,3]].each do |x,flag,result|
          context "case" do
            let(:value) { x }
            subject { f(value,flag) }
            it { is_expected.to eq(result) }
          end
        end
        it do
          [0,5].each { |n| expect(f(n,true)).to eq(n) }
        end
        [[4,4]].each { |n,want| it { expect(f(n,false)).to eq(want) } }
      end
    SPEC
    rows = audit.trim_examples.values.flatten
    assert_equal [[[-2,false],-2],[[3,true],3],[[0,true],0],[[5,true],5],[[4,false],4]],
      rows.map { |r| r.values_at("inputs","expected") }
    assert_equal [0,1,0,1,0], rows.map { |r| r["iteration"] }
  end

  def test_trim_table_scope_and_limit
    audit = scan(<<~'SPEC')
      def f(n); n; end
      RSpec.describe do
        let(:n) { 7 }
        let(:outer) { n }
        [1,2].each do |n|
          it { expect(f(n)).not_to eq(outer) }
        end
        it { expect(f(n)).to eq(7) }
      end
    SPEC
    rows = audit.trim_examples.values.flatten
    assert_equal [[[1],7,0],[[2],7,1],[[7],7,nil]], rows.map { |r| r.values_at("inputs","expected","iteration") }
    [96,97].each do |n|
      source = "def f(x); x; end; RSpec.describe { #{Array.new(n,1).inspect}.each { |x| it { expect(f(x)).to eq(x) } } }"
      assert_equal (n == 96 ? 96 : 0), scan(source).trim_examples.values.flatten.size
    end
  end

  def test_trim_rejects_unsafe_tables
    audit = scan(<<~'SPEC')
      def f(x); x; end
      RSpec.describe do
        [[1,2],[3]].each { |x,y| it { expect(f(x)).to eq(y) } }
        [1,unknown].each { |x| it { expect(f(x)).to eq(0) } }
        [1].each { |x| it { x += 1; expect(f(x)).to eq(1) } }
        [1].each { |x| it { |x| expect(f(x)).to eq(1) } }
        [1].each { |x| let(:value) { x }; it { expect(f(value)).to eq(1) } }
        [1].each { |x| it { expect(f(x)).to eq(1) }; break }
      end
    SPEC
    assert_empty audit.trim_examples
  end

  def test_trim_unnamed_subject
    audit = scan(<<~'SPEC')
      def compute(n); n; end
      RSpec.describe do
        let(:input) { -3 }
        subject { compute(input) }
        it { is_expected.to eq(-3) }
        context "eager replacement" do
          let!(:input) { 4 }
          it { is_expected.to eq(4) }
        end
        context "shadowed" do
          let(:is_expected) { other }
          it { is_expected.to eq(98) }
        end
        context "receiver cycle" do
          let(:obj) { obj }
          it { expect(obj.compute(1)).to eq(1) }
        end
      end
    SPEC
    assert_equal [-3], audit.trim_examples.values.flatten.map { |r| r["expected"] }
  end

  def test_trim_memoized_examples
    audit = RailsFormal::GenSourceAudit.new
    audit.scan("class Fee; def compute(x,flag); x; end; end","app/fee.rb")
    audit.scan(<<~'SPEC', "spec/fee_spec.rb")
      RSpec.describe Fee do
        subject(:answer) { calculator.compute(amount, enabled) }
        let(:calculator) { described_class.new }
        let(:enabled) { false }
        let(:amount) { 2 }
        let(:expected) { amount }
        it { expect(answer).to eq(expected) }
        context "override" do
          it { is_expected.to eq(expected) }
          let(:amount) { -4 }
          let(:enabled) { true }
        end
        context "cycle" do
          let(:amount) { other }
          let(:other) { amount }
          it { expect(answer).to eq(0) }
        end
        context "ambiguous" do
          let(:amount) { 9 }
          let(:amount) { 8 }
          it { is_expected.to eq(8) }
        end
        context "side effects" do
          let(:amount) { raise; 9 }
          it { expect(subject).to eq(9) }
        end
        context "unknown receiver" do
          let(:calculator) { factory }
          it { expect(subject).to eq(2) }
        end
        it { expect(subject).not_to eq(5) }
      end
    SPEC
    rows = audit.trim_examples.values.flatten
    assert_equal [[[2,false],2,true],[[-4,true],-4,true],[[2,false],5,false]],
      rows.map { |r| r.values_at("inputs","expected","positive") }
  end

  def test_trim_instance_index
    audit = RailsFormal::GenSourceAudit.new
    audit.scan(<<~'SPEC', "spec/fee_spec.rb")
      RSpec.describe Sales::Fee do
        it { expect(described_class.new.compute(1)).to eq(2) }
        it { expect(::Sales::Fee.new().compute(2)).to eq(3) }
        it { expect(described_class.compute(3)).to eq(5) }
        it { expect(described_class.new(4).compute(1)).to eq(5) }
        it { expect(described_class.new { 1 }.compute(1)).to eq(3) }
        it { expect(described_class&.new.compute(4)).to eq(5) }
        it { expect(described_class.new&.compute(4)).to eq(5) }
        it { expect(factory.new.compute(5)).to eq(6) }
        it { expect(new.compute(6)).to eq(7) }
        it { expect(Sales.new.compute(7)).to eq(8) }
      end
    SPEC
    audit.scan(<<~'APP', "app/fee.rb")
      module Sales
        def compute(x); x; end
        class Fee
          def compute(x); x+1; end
          def self.compute(x); x+2; end
        end
      end
    APP
    by_line = audit.trim_examples.to_h { |node,rows| [node.location.start_line, rows.map { |r| r["inputs"] }] }
    assert_equal({4=>[[1],[2]], 5=>[[3]]}, by_line)
    audit.scan("class Sales::Fee; def compute(x); 0; end; end", "app/duplicate.rb")
    assert_equal [[3]], audit.trim_examples.values.flatten.map { |r| r["inputs"] }
  end

  def test_trim_split_application
    check_split_application("self.", "")
  end

  def test_trim_split_instance
    check_split_application("", ".new")
  end

  def check_split_application(definition, constructor)
    Dir.mktmpdir do |dir|
      %w[app spec].each { |name| Dir.mkdir(File.join(dir,name)) }
      File.write(File.join(dir,"app","charge.rb"), <<~RUBY)
        module Billing
          class Charge
            def #{definition}compute(x)
              eval((x < 2 ? " x += 3 " : " x *= 2 ").strip)
            end
          end
        end
      RUBY
      spec = File.join(dir,"spec","charge_spec.rb")
      File.write(spec, <<~SPEC)
        require_relative "../app/charge"
        RSpec.describe Billing::Charge do
          it { expect(described_class#{constructor}.compute(-1)).to eq(2) }
          it { expect(Billing::Charge#{constructor}.compute(2)).to eq(4) }
        end
      SPEC
      out = File.join(dir,"out")
      capture_io { assert_equal 1, RailsFormal::GenAudit.run(["--app",dir,"--out",out,"--runtime"]) }
      doc = JSON.parse(File.read(File.join(out,"audit.json")))
      assert_equal 0, doc.dig("runtime","exit_code")
      rows = doc["units"].first["dynamic"].first.fetch("trim_expectations")
      assert_equal [3,4], rows.map { |r| r["line"] }
      assert_equal %w[proved proved], rows.map { |r| r["model_status"] }
      assert rows.all? { |r| r["dispatch"] == "unknown" && r["spec_path"] == "spec/charge_spec.rb" &&
        r["spec_sha256"] == Digest::SHA256.file(spec).hexdigest }
      assert_equal "unknown", doc["whole_program"]
    end
  end

  def test_trim_source_index
    spec = <<~'SPEC'
      RSpec.describe Sales::Price do
        it { expect(described_class.compute(3)).to eq(6) }
        context "negative" do
          it { expect(::Sales::Price.compute(-2)).not_to eq(1) }
        end
        it { expect(object.compute(9)).to eq(0) }
        it { expect(Other::Price.compute(7)).to eq(0) }
        it { expect(described_class&.compute(1)).to eq(2) }
        describe Other::Price do
          it { expect(described_class.compute(1)).to eq(3) }
        end
      end
    SPEC
    source = 'module Sales; class Price; def self.compute(x); x * 2; end; end; end'
    audit = RailsFormal::GenSourceAudit.new
    audit.scan(spec,"spec/price_spec.rb")
    assert_empty audit.trim_examples
    audit.scan(source,"app/price.rb")
    rows = audit.trim_examples.values.flatten
    assert_equal [[3],[-2]], rows.map { |r| r["inputs"] }
    assert rows.all? { |r| r["spec_path"] == "spec/price_spec.rb" && r["spec_sha256"] == Digest::SHA256.hexdigest(spec) }
    audit.scan("class Sales::Price; def self.compute(x); 0; end; end","app/duplicate.rb")
    assert_empty audit.trim_examples
  end

  def test_trim_example_boundaries
    source = <<~'SPEC'
      def compute(n); n; end
      RSpec.describe do
        it { expect(compute(-7)).to_not eq(-8) }
        it { expect(compute(1)).to eq(1,2) }
        it { expect(compute(1)).to eq(1) { 2 } }
        it { expect(compute(1))&.to eq(1) }
        it { expect(compute(1)).to eq(some_call) }
        it { expect(compute(1)).to eq(1) if enabled }
      end
    SPEC
    rows = scan(source).trim_examples.values.flatten
    assert_equal [{"inputs"=>[-7], "line"=>3, "positive"=>false, "expected"=>-8}], rows
    assert_empty scan(source + "def compute(n); 42; end").trim_examples
  end

  def test_trim_literal_expectations
    Dir.mktmpdir do |dir|
      Dir.mkdir(File.join(dir, "spec"))
      File.write(File.join(dir, "spec", "x_spec.rb"), <<~'SPEC')
        def calculate(flag,x)
          begin; x += 1; y = (x *= 2; x + 4); end
          eval((flag ? " x += y " : " y -= x ").strip)
        end
        RSpec.describe do
          context "values" do
            it { expect(calculate(true,3)).to eq(20) }
            specify { expect(calculate(false,-2)).not_to eq(0) }
            example { expect(calculate(true,3)).to eq(21) }
            it { expect(calculate(1,3)).to eq(20) }
            it { expect(obj.calculate(true,3)).to eq(20) }
            it { expect(calculate(true,unknown)).to eq(20) }
          end
        end
      SPEC
      out = File.join(dir, "out")
      capture_io { assert_equal 1, RailsFormal::GenAudit.run(["--app", dir, "--out", out]) }
      doc = JSON.parse(File.read(File.join(out, "audit.json")))
      rows = doc["units"].first["dynamic"].first.fetch("trim_expectations")
      assert_equal [7,8,9,10], rows.map { |r| r["line"] }
      assert_equal %w[proved proved unknown unknown], rows.map { |r| r["model_status"] }
      assert rows.all? { |r| r["dispatch"] == "unknown" && r["status"] == "unknown" }
      assert_equal "unknown", doc["whole_program"]
    end
  end

  def test_trim_merge_nested_groups
    source = 'def choose(x,flag); begin; x += 1; y = (x *= 2; x + 4); end; eval((flag ? " x += y " : " y -= x ").strip); end'
    check_merge_outputs(source, [[4, 4], [8, 4], [12, 4], [16, 4]])
  end

  def check_merge_outputs(source, outputs)
    audit = RailsFormal::GenSourceAudit.new
    audit.scan(source, "generator.rb")
    site = audit.units.first.fetch("dynamic").first
    builder = audit.trim_merge.fetch(site.object_id)

    object = Object.new
    object.instance_eval(source)
    [-1, 0, 1, 2].zip(outputs).each do |x, expected|
      assert_equal expected[0], object.choose(x, true)
      assert_equal expected[1], object.choose(x, false)
    end

    Dir.mktmpdir do |dir|
      equations = {}
      RailsFormal::GenEvalStatic.analyze(audit, nil, dir) do |key, sha, eq|
        equations[sha] = eq
      end

      code = builder.prefix_execution(
        site,
        audit.units,
        audit.trim_rows.fetch(site.object_id),
        audit.trim_links.fetch(site.object_id),
        equations
      )
      refute_nil code
      assert code.include?("theorem trimReturnsInteger ")
      examples = [-1, 0, 1, 2].zip(outputs).flat_map do |x, results|
        [true, false].zip(results).map do |flag, expected|
          "example : trimReturn (#{x}) #{flag} = some (#{expected}) := by decide"
        end
      end
      code += "\n" + examples.join("\n") + "\n"
      result = RailsFormal::GenAudit.verify(dir, "trim-merge-compound.lean", code)
      assert_equal "proved", result.fetch("status"), result.inspect

      mutated_code = code.gsub(
        "TrimVM.prefixValue (trimPrefixLocals v0 v1) 5",
        "TrimVM.prefixValue (trimPrefixLocals v0 v1) 3"
      )
      refute_equal code, mutated_code
      assert_equal "unknown",
        RailsFormal::GenAudit.verify(dir, "trim-merge-compound-negative.lean", mutated_code).fetch("status")
    end
  end

  def test_trim_merge_execution
    source = 'def choose(x,flag); y = x + 2; if x > 0; x = y * 2; y = x + 3; else; y = y - 1; end; eval((flag ? " x += y " : " y -= x ").strip); end'
    audit = RailsFormal::GenSourceAudit.new
    audit.scan(source, "generator.rb")
    site = audit.units.first.fetch("dynamic").first
    builder = audit.trim_merge.fetch(site.object_id)

    object = Object.new
    object.instance_eval(source)
    [-1, 0, 1, 2].zip([[-1, 1], [1, 1], [15, 3], [19, 3]]).each do |x, expected|
      assert_equal expected[0], object.choose(x, true)
      assert_equal expected[1], object.choose(x, false)
    end

    Dir.mktmpdir do |dir|
      equations = {}
      RailsFormal::GenEvalStatic.analyze(audit, nil, dir) do |key, sha, eq|
        equations[sha] = eq
      end

      code = builder.prefix_execution(
        site,
        audit.units,
        audit.trim_rows.fetch(site.object_id),
        audit.trim_links.fetch(site.object_id),
        equations
      )
      refute_nil code
      result = RailsFormal::GenAudit.verify(dir, "trim-merge-execution.lean", code)
      assert_equal "proved", result.fetch("status"), result.inspect

      mutated_code = code.gsub(
        "TrimVM.prefixValue (trimPrefixLocals v0 v1) 5",
        "TrimVM.prefixValue (trimPrefixLocals v0 v1) 3"
      )
      refute_equal code, mutated_code
      assert_equal "unknown",
                   RailsFormal::GenAudit.verify(dir, "tampered-trim-merge.lean", mutated_code).fetch("status")
    end
  end

  def test_trim_flow_execution
    source = 'def choose(x,flag); if x > 0; x = x + 4; else; x = x - 4; end; if x > 5; x = x * 2; else; x = x + 1; end; eval((flag ? " x += 3 " : " x *= 2 ").strip); end'
    audit = RailsFormal::GenSourceAudit.new
    audit.scan(source, "generator.rb")
    site = audit.units.first.fetch("dynamic").first
    builder = audit.trim_flow.fetch(site.object_id)

    object = Object.new
    object.instance_eval(source)
    [-1, 0, 1, 2].zip([[-1, -8], [0, -6], [9, 12], [15, 24]]).each do |x, expected|
      assert_equal expected[0], object.choose(x, true)
      assert_equal expected[1], object.choose(x, false)
    end

    Dir.mktmpdir do |dir|
      equations = {}
      RailsFormal::GenEvalStatic.analyze(audit, nil, dir) do |key, sha, eq|
        equations[sha] = eq
      end

      code = builder.prefix_execution(
        site,
        audit.units,
        audit.trim_rows.fetch(site.object_id),
        audit.trim_links.fetch(site.object_id),
        equations
      )
      refute_nil code
      result = RailsFormal::GenAudit.verify(dir, "trim-flow-execution.lean", code)
      assert_equal "proved", result.fetch("status"), result.inspect

      comparison = builder.sequence[13].grep(Array).select { |item| item.first == :opt_gt }.last
      refute_nil comparison
      comparison[0] = :opt_lt
      comparison[1][:mid] = :<

      mutated_code = builder.prefix_execution(
        site,
        audit.units,
        audit.trim_rows.fetch(site.object_id),
        audit.trim_links.fetch(site.object_id),
        equations
      )
      refute_nil mutated_code
      assert_equal "unknown",
                   RailsFormal::GenAudit.verify(dir, "tampered-trim-flow.lean", mutated_code).fetch("status")
    end
  end

  def test_trim_branch_execution
    source = 'def choose(x,flag); x = x > 0 ? x + 4 : x - 4; eval((flag ? " x += 3 " : " x *= 2 ").strip); end'
    check_trim_branch(source, -1)
  end

  def test_trim_branch_rejects_unsafe_values
    ["if x > 0; 1; elsif x < 0; 2; end",
     "unless x > 0; 2; end",
     "case; when x > 0; 2; end",
     "case; when x > 0; puts x; 2; else; 3; end",
     "case x; when 1; 2; else; 3; end"].each do |expr|
      source = 'def choose(x,flag); x = ' + expr + '; eval((flag ? " x += 3 " : " x *= 2 ").strip); end'
      audit = RailsFormal::GenSourceAudit.new
      audit.scan(source, "generator.rb")
      site = audit.units.first.fetch("dynamic").first
      builder = audit.trim_branch.fetch(site.object_id)
      assert_nil builder.prefix_execution(site, audit.units, audit.trim_rows.fetch(site.object_id),
                                          audit.trim_links.fetch(site.object_id),
                                          Hash.new { flunk "unsupported expression reached execution" })
    end
  end

  def test_trim_branch_elsif_value
    check_trim_branch('def choose(x,flag); x = if x < 0; x-4; elsif x == 0; 12; else; x+4; end; eval((flag ? " x += 3 " : " x *= 2 ").strip); end', 15)
  end

  def test_trim_branch_unless_value
    check_trim_branch('def choose(x,flag); x = unless x > 0; x-4; else; x+4; end; eval((flag ? " x += 3 " : " x *= 2 ").strip); end', -1)
  end

  def test_trim_branch_case_value
    check_trim_branch('def choose(x,flag); x = case; when x < 0; x-4; when x < 1; 12; else; x+4; end; eval((flag ? " x += 3 " : " x *= 2 ").strip); end', 15)
  end

  def check_trim_branch(source, at_zero)
    audit = RailsFormal::GenSourceAudit.new
    audit.scan(source, "generator.rb")
    site = audit.units.first.fetch("dynamic").first
    builder = audit.trim_branch.fetch(site.object_id)

    object = Object.new
    object.instance_eval(source)
    assert_equal 14, object.choose(7, true)
    assert_equal(-22, object.choose(-7, false))
    assert_equal(at_zero, object.choose(0, true))

    Dir.mktmpdir do |dir|
      equations = {}
      RailsFormal::GenEvalStatic.analyze(audit, nil, dir) do |key, sha, eq|
        equations[sha] = eq
      end

      code = builder.prefix_execution(site, audit.units, audit.trim_rows.fetch(site.object_id), audit.trim_links.fetch(site.object_id), equations)
      refute_nil code
      result = RailsFormal::GenAudit.verify(dir, "trim-branch-execution.lean", code)
      assert_equal "proved", result.fetch("status"), result.inspect

      theorem_start = code.index("theorem trimPrefixState")
      refute_nil theorem_start
      tampered = code.dup
      literal_offset = tampered.index("(4 : Int)", theorem_start)
      refute_nil literal_offset
      tampered[literal_offset, "(4 : Int)".length] = "(5 : Int)"
      assert_equal "unknown", RailsFormal::GenAudit.verify(dir, "tampered-branch.lean", tampered).fetch("status")
    end
  end

  def test_trim_prefix_execution
    source = 'def choose(x,flag); y = x + 4; x = y * 2; eval((flag ? " x += 3 " : " x *= 2 ").strip); end'
    check_trim_prefix(source)
  end

  def test_trim_prefix_compound
    source = 'def choose(x,flag); y = x; y += 4; x = y; x *= 2; eval((flag ? " x += 3 " : " x *= 2 ").strip); end'
    check_trim_prefix(source)
  end

  def check_trim_prefix(source)
    audit = RailsFormal::GenSourceAudit.new
    audit.scan(source, "generator.rb")
    site = audit.units.first.fetch("dynamic").first
    rows = audit.trim_rows.fetch(site.object_id)
    links = audit.trim_links.fetch(site.object_id)
    builder = audit.trim_prefix.fetch(site.object_id)

    object = Object.new
    object.instance_eval(source)
    assert_equal 25, object.choose(7, true)
    assert_equal 44, object.choose(7, false)

    Dir.mktmpdir do |dir|
      equations = {}
      RailsFormal::GenEvalStatic.analyze(audit, nil, dir) do |key, sha, eq|
        equations[sha] = eq
      end

      code = builder.prefix_execution(site, audit.units, rows, links, equations)
      refute_nil code
      result = RailsFormal::GenAudit.verify(dir, "trim-prefix-execution.lean", code)
      assert_equal "proved", result.fetch("status"), result.inspect

      wrong_slot = code.gsub(/(TrimVM\.prefixValue \(trimPrefixLocals [^)]+\) )5\)/) { "#{$1}3)" }
      refute_equal code, wrong_slot
      assert_equal "unknown", RailsFormal::GenAudit.verify(dir, "wrong-slot.lean", wrong_slot).fetch("status")

      theorem_start = code.index("theorem trimPrefixState")
      refute_nil theorem_start
      tampered = code.dup
      replacement_start = theorem_start + "theorem trimPrefixState".length
      before, after = tampered[0...replacement_start], tampered[replacement_start..]
      refute_nil after.index("(4 : Int)")
      forged = before + after.sub("(4 : Int)", "(5 : Int)")
      refute_equal code, forged
      assert_equal "unknown",
                   RailsFormal::GenAudit.verify(dir, "trim-prefix-execution-tampered.lean", forged).fetch("status")
    end
  end

  def test_trim_execution
    source = 'def choose(x,flag); eval((x > 0 ? " x += 3 " : (flag ? " x *= 2 " : " x -= 1 ")).strip); end'
    audit = RailsFormal::GenSourceAudit.new
    audit.scan(source, "generator.rb")
    site = audit.units.first.fetch("dynamic").first
    rows = audit.trim_rows.fetch(site.object_id)
    links = audit.trim_links.fetch(site.object_id)
    builder = audit.trim_bytecode.fetch(site.object_id)

    Dir.mktmpdir do |dir|
      equations = {}
      RailsFormal::GenEvalStatic.analyze(audit, nil, dir) do |key, sha, eq|
        equations[sha] = eq
      end

      code = builder.execution(site, audit.units, rows, links, equations)
      refute_nil code
      code += "\nexample : trimReturn (7) true = some (10) := by decide\n"
      result = RailsFormal::GenAudit.verify(dir, "trim-execution.lean", code)
      assert_equal "proved", result.fetch("status"), result.inspect

      wrong = code + "\nexample : trimReturn (7) true = some (11) := by decide\n"
      assert_equal "unknown", RailsFormal::GenAudit.verify(dir, "wrong-return.lean", wrong).fetch("status")

      missing_equations = equations.dup
      missing_equations.delete(equations.keys.first)
      assert_nil builder.execution(site, audit.units, rows, links, missing_equations)

      theorem_start = code.index("theorem trimExecuted")
      refute_nil theorem_start
      tampered = Marshal.load(Marshal.dump(equations))
      equation = tampered.fetch(equations.keys.first)
      equation[2] = "none"
      forged = builder.execution(site, audit.units, rows, links, tampered)
      refute_nil forged
      assert_equal "unknown",
                   RailsFormal::GenAudit.verify(dir, "trim-execution-tampered.lean", forged).fetch("status")
    end
  end

  def test_trim_correspondence
    source = 'def choose(x,flag); eval((x > 0 ? " x += 3 " : (flag ? " x *= 2 " : " x -= 1 ")).strip); end'
    audit = RailsFormal::GenSourceAudit.new
    audit.scan(source, "generator.rb")
    site = audit.units.first.fetch("dynamic").first
    rows = audit.trim_rows.fetch(site.object_id)
    links = audit.trim_links.fetch(site.object_id)

    builder = audit.trim_bytecode.fetch(site.object_id)
    code = builder.correspondence(site, audit.units, rows, links)
    refute_nil code
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenAudit.verify(dir, "trim-correspondence.lean", code)
      assert_equal "proved", result.fetch("status"), result.inspect

      theorem_start = code.index("theorem trimCorrespondence")
      refute_nil theorem_start
      theorem = code[theorem_start..]
      assert_includes theorem, "some ("
      forged = code[0...theorem_start] + theorem.sub("some (", "some (99 :: ")
      refute_equal code, forged
      result = RailsFormal::GenAudit.verify(dir, "trim-correspondence-forged.lean", forged)
      assert_equal "unknown", result.fetch("status"), result.inspect
    end
  end

  def test_trim_decode
    source = 'def choose(x,flag); eval((x > 0 ? " [x += 3] " : " [x *= 2] ").strip.delete_prefix("[").delete_suffix("]")); end'
    audit = RailsFormal::GenSourceAudit.new
    audit.scan(source, "generator.rb")
    site = audit.units.first.fetch("dynamic").first
    rows = audit.trim_rows.fetch(site.object_id)
    links = audit.trim_links.fetch(site.object_id)

    builder = audit.trim_bytecode.fetch(site.object_id)
    code = builder.build(site, audit.units, rows, links)
    refute_nil code
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenAudit.verify(dir, "trim-bytecode.lean", RailsFormal::GenTrimDecode.certificate(builder.sequence, code))
      assert_equal "proved", result.fetch("status"), result.inspect

      branch = builder.sequence[13].grep(Array).find { |ins| ins.first == :branchunless }
      branch[0] = :branchif
      branchif = RailsFormal::GenTrimDecode.certificate(builder.sequence, code)
      assert_equal "unknown", RailsFormal::GenAudit.verify(dir, "trim-bytecode-branchif.lean", branchif).fetch("status")
      branch[0] = :branchunless

      comparison = builder.sequence[13].grep(Array).find { |ins| ins.first == :opt_gt }
      comparison[1][:flag] = 17
      changed_flag = RailsFormal::GenTrimDecode.certificate(builder.sequence, code)
      assert_equal "unknown", RailsFormal::GenAudit.verify(dir, "trim-bytecode-flag.lean", changed_flag).fetch("status")
    end
  end

  def test_trim_bytecode
    source = 'def choose(x,flag); eval((x > 0 ? " [x += 3] " : " [x *= 2] ").strip.delete_prefix("[").delete_suffix("]")); end'
    audit = RailsFormal::GenSourceAudit.new
    audit.scan(source, "generator.rb")
    site = audit.units.first.fetch("dynamic").first
    rows = audit.trim_rows.fetch(site.object_id)
    links = audit.trim_links.fetch(site.object_id)

    builder = audit.trim_bytecode.fetch(site.object_id)
    code = builder.build(site, audit.units, rows, links)
    refute_nil code
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenAudit.verify(dir, "trim-bytecode.lean", code)
      assert_equal "proved", result.fetch("status"), result.inspect

      branch = builder.sequence[13].grep(Array).find { |ins| ins.first == :branchunless }
      comparison = builder.sequence[13].grep(Array).find { |ins| ins.first == :opt_gt }
      branch[0] = :branchif
      branch_result = RailsFormal::GenAudit.verify(
        dir,
        "trim-bytecode-branchif.lean",
        builder.build(site, audit.units, rows, links)
      )
      assert_equal "unknown", branch_result.fetch("status"), branch_result.inspect
      branch[0] = :branchunless
      target = branch[1]
      branch[1] = builder.sequence[13].grep(Array).find { |ins| ins.first == :jump }.fetch(1)
      redirected = builder.build(site, audit.units, rows, links)
      refute_nil redirected
      assert_equal "unknown", RailsFormal::GenAudit.verify(dir, "redirected.lean", redirected)["status"]
      branch[1] = target

      comparison[0] = :opt_lt
      comparison[1][:mid] = :<
      comparison_result = RailsFormal::GenAudit.verify(
        dir,
        "trim-bytecode-opt-lt.lean",
        builder.build(site, audit.units, rows, links)
      )
      assert_equal "unknown", comparison_result.fetch("status"), comparison_result.inspect
      comparison[0] = :opt_gt
      comparison[1][:mid] = :>

      comparison[1][:flag] = 0
      assert_nil builder.build(site, audit.units, rows, links)
    end
  end

  def test_trim_paths
    source = 'def choose(x,flag); eval((flag ? " [x += 3] " : " [x *= 2] ").strip.delete_prefix("[").delete_suffix("]")); end'
    audit = RailsFormal::GenSourceAudit.new
    audit.scan(source, "generator.rb")
    site = audit.units.first.fetch("dynamic").first
    rows = audit.trim_rows.fetch(site.object_id)
    links = audit.trim_links.fetch(site.object_id)

    builder = audit.trim_paths.fetch(site.object_id)
    code = builder.build(site, audit.units, rows, links)
    refute_nil code
    Dir.mktmpdir do |dir|
      result = RailsFormal::GenAudit.verify(dir, "trim-paths.lean", code)
      assert_equal "proved", result.fetch("status"), result.inspect

      swapped = site.merge("candidate_guards" => site.fetch("candidate_guards").reverse)
      swapped_code = builder.build(swapped, audit.units, rows, links)
      refute_nil swapped_code
      swapped_result = RailsFormal::GenAudit.verify(dir, "trim-paths-swapped-guards.lean", swapped_code)
      assert_equal "unknown", swapped_result.fetch("status"), swapped_result.inspect

      reversed = site.merge("candidates" => site.fetch("candidates").reverse)
      assert_nil builder.build(reversed, audit.units, rows, links)
    end
  end

  def test_trim_chain
    source = 'def choose(x,flag); eval((flag ? " [x += 3] " : " [x *= 2] ").strip.delete_prefix("[").delete_suffix("]")); end'
    audit = RailsFormal::GenSourceAudit.new
    audit.scan(source, "generator.rb")
    site = audit.units.first.fetch("dynamic").first
    rows = audit.trim_rows.fetch(site.object_id)
    links = audit.trim_links.fetch(site.object_id)

    code = RailsFormal::GenTrimChain.certificate(rows, links, site, audit.units)
    refute_nil code
    Dir.mktmpdir do |dir|
      assert_equal "proved", RailsFormal::GenAudit.verify(dir, "trim-chain.lean", code).fetch("status")

      mutated_links = Marshal.load(Marshal.dump(links))
      terminal_steps = mutated_links.each_index.select do |index|
        rows[index].last
      end
      assert_equal 2, terminal_steps.length
      first_parent = mutated_links[terminal_steps[0]].first
      second_parent = mutated_links[terminal_steps[1]].first
      mutated_links[terminal_steps[0]][0] = second_parent
      mutated_links[terminal_steps[1]][0] = first_parent
      mutated_code = RailsFormal::GenTrimChain.certificate(rows, mutated_links, site, audit.units)
      assert_nil mutated_code
      # Keep the first two valid steps and splice in the other branch's valid last step.
      tails = code.lines.grep(/^theorem trimChain/).map { |line| line[/\(6, .*$/] }
      refute_equal tails.first, tails.last
      forged = code.sub(tails.first, tails.last)
      assert_equal "unknown", RailsFormal::GenAudit.verify(dir, "spliced.lean", forged)["status"]

      changed_rows = Marshal.load(Marshal.dump(rows))
      changed_rows.first[3] = "wrong"
      assert_nil RailsFormal::GenTrimChain.certificate(changed_rows, links, site, audit.units)

      invalid_links = Marshal.load(Marshal.dump(links))
      invalid_links.each_with_index do |link, index|
        link[0] = index
      end
      assert_nil RailsFormal::GenTrimChain.certificate(rows, invalid_links, site, audit.units)

      forward_links = Marshal.load(Marshal.dump(links))
      forward_links[0][0] = 1
      assert_nil RailsFormal::GenTrimChain.certificate(rows, forward_links, site, audit.units)
    end
  end

  def test_trim_certificate
    source = 'def choose(x,flag); eval((flag ? " [x += 3] " : " [x *= 2] ").strip.delete_prefix("[").delete_suffix("]")); end'
    audit = RailsFormal::GenSourceAudit.new
    audit.scan(source, "generator.rb")
    site = audit.units.first.fetch("dynamic").first
    rows = audit.trim_rows.fetch(site.object_id)

    assert_equal 6, rows.length
    assert_equal 2, rows.count { |row| row.last == true }

    code = RailsFormal::GenTrim.certificate(rows, site, audit.units)
    refute_nil code
    Dir.mktmpdir do |dir|
      assert_equal "proved", RailsFormal::GenAudit.verify(dir, "trim.lean", code).fetch("status")

      mutated = Marshal.load(Marshal.dump(rows))
      index = mutated.index { |row| row.last != true }
      mutated[index][3] = "wrong"
      assert_equal "unknown", RailsFormal::GenAudit.verify(dir, "trim-mutated.lean", RailsFormal::GenTrim.certificate(mutated, site, audit.units)).fetch("status")

      changed_terminal = Marshal.load(Marshal.dump(rows))
      terminal = changed_terminal.index { |row| row.last == true }
      changed_terminal[terminal][3] = "wrong"
      assert_nil RailsFormal::GenTrim.certificate(changed_terminal, site, audit.units)

      assert_nil RailsFormal::GenTrim.certificate(rows.take(rows.length - 1), site, audit.units)
    end
  end

  def test_trim_edges
    cases = {
      '"  value  ".lstrip' => 'value  ',
      '"  value  ".rstrip' => '  value',
      '"  value  ".strip' => 'value',
      '"value\\r\\n".chomp' => 'value',
      '"valueEND".chomp("END")' => 'value',
      '"value\\r\\n".chop' => 'value',
      '"value".delete_prefix("x")' => 'value',
      '"value".delete_suffix("")' => 'value',
      '"xxvalue".delete_prefix("x")' => 'xvalue'
    }

    cases.each do |expr, expected|
      source = "def dormant(x); eval(#{expr}); end"
      values = scan(source).eval_scopes.values.fetch(0)[1].values
      assert_equal [expected], values
    end
  end

  def test_unobserved_trimmed_sources
    source = 'def choose(x,flag); eval((flag ? "  [x += 3] " : " [x *= 2] ").strip.delete_prefix("[").delete_suffix("]")); end'
    scan = scan(source)

    assert_equal ["x *= 2", "x += 3"].sort, scan.eval_scopes.values.first[1].values.sort

    Dir.mktmpdir do |dir|
      models = RailsFormal::GenEvalStatic.analyze(scan, nil, dir)
      assert_equal ["proved", "proved"], models.map { |row| row.fetch("model_status") }.sort
      assert_equal ["unknown", "unknown"], models.map { |row| row.fetch("status") }.sort
      assert_equal ["unobserved", "unobserved"], models.map { |row| row.fetch("instruction_comparison") }.sort
      models.each do |model|
        assert_includes File.read(File.join(dir, model.fetch("file"))), "theorem evalScope"
      end
    end

    trusted = Class.new do
      class_eval(source)
    end
    [false, true].each do |flag|
      (-4..4).each do |x|
        assert_equal (flag ? x + 3 : x * 2), trusted.new.choose(x, flag)
      end
    end

    ['strip!', '&.strip', 'delete_suffix(flag)', 'strip { raise }', 'delete_prefix(1)', 'chomp(flag)'].each do |call|
      operator = call.start_with?('&') ? '' : '.'
      assert_empty scan(%Q{def choose(x,flag); eval("x += 3"#{operator}#{call}); end}).eval_scopes
    end
  end

  def test_substituted_dormant_matchers
    audit = scan(<<~'RUBY')
      def dormant(flag)
        op = flag ? "<" : "<="
        template = 'RSpec::Matchers.define(:gate) { |n| match { |x| x TOKEN n } }'
        eval(template.gsub("TOKEN", op))
      end
    RUBY
    call = audit.units.first["dynamic"].first
    assert_equal [1, 2], call["candidates"]
    assert_equal 2, audit.proofs.length

    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(audit, dir)
      checks = audit.proofs.map(&:first)
      assert_equal %w[proved proved], checks.map { |entry| entry["static_predicate_check"] }
      assert_equal %w[le lt], checks.map { |entry| entry.dig("static_predicate","op") }.sort
      assert_equal %w[unknown unknown], checks.map { |entry| entry["dispatch"] }
      assert_equal "unknown", call["status"]
    end
  end

  def test_literal_substitutions
    [
      ["aaaa", "aa", "b"],
      ["あいあ", "あ", ""],
      ["zz", "x", "y"]
    ].each do |text, pattern, replacement|
      [:sub, :gsub].each do |op|
        source = "eval(#{text.inspect}.#{op}(#{pattern.inspect},#{replacement.inspect}))"
        audit = scan(source)
        assert_equal Digest::SHA256.hexdigest(text.public_send(op, pattern, replacement)),
                     audit.units.fetch(1)["sha256"]
      end
    end

    [
      'eval("aaaa".gsub(/aa/,"b"))',
      'eval("aaaa".gsub("","b"))',
      'eval("aaaa".gsub("aa","\\\\1"))',
      "eval(#{("a" * 300).inspect}.gsub('a',#{("b" * 300).inspect}))"
    ].each do |source|
      refute scan(source).units.first.fetch("dynamic").first.key?("candidates")
    end
  end

  def test_never_run_alternatives_remain_conditional
    audit = scan(<<~'RUBY')
      def dormant(flag)
        name = flag ? "first" : "second"
        factor = 7
        body = "def " + "#{name}(x) = x * #{factor}"
        eval(body)
      end
    RUBY
    call = audit.units.first["dynamic"].first
    assert_equal "unknown",call["status"]
    assert_equal [1,2],call["candidates"]
    assert_equal %w[first second],audit.proofs.map { |entry,| entry["name"] }
    Dir.mktmpdir do |dir|
      RailsFormal::GenAudit.source_proof(audit,dir)
      assert_equal %w[proved proved],audit.proofs.map { |entry,| entry["status"] }
      assert_equal "unknown",call["status"]
    end
  end

  def test_intervening_writes_calls_and_shadowing
    [
      's = "def f(x) = x"; s = input; eval(s)',
      's = "def f(x) = x"; s.replace(input); eval(s)',
      's = "def f(x) = x"; def another(s); eval(s); end',
      's = "def f(x) = x"; 2.times { |s| eval(s) }',
      's = "def f(x) = x"; eval("#{unknown}#{s}")'
    ].each do |source|
      audit = scan(source)
      assert_empty audit.proofs,source
      assert_equal "unknown",audit.units.first["dynamic"].first["status"]
    end
  end

  def test_bounded_cross_product
    audit = scan('a = flag ? "a" : "b"; eval(a+a+a+a+a)')
    assert_equal 1,audit.units.size
    assert_equal "unknown",audit.units.first["dynamic"].first["status"]
  end
end

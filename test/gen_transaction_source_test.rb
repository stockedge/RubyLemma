require "minitest/autorun"
require "tmpdir"
require_relative "../lib/rails_formal/gen_audit"
require_relative "../lib/rails_formal/gen_source_audit"

require_relative "../lib/rails_formal/gen_transaction_observation"
require_relative "../lib/rails_formal/gen_transaction_insert"

class GenTransactionSourceTest < Minitest::Test
  def source
    <<~RUBY
      RSpec.describe do
        it do
          debit = Account.create!(balance: 10)
          credit = Account.create!(balance: 1)
          Account.transaction do
            debit.decrement!(:balance, 4)
            Account.transaction(requires_new: true) do
              credit.increment!(:balance, 4)
            end
          end
          expect(debit.reload.balance).to eq(6)
          expect(credit.reload.balance).to eq(5)
        end
      end
    RUBY
  end

  def test_joined_transaction_has_no_savepoint_and_preserves_expected_updates
    text = source
      .gsub("Account", "Inventory")
      .gsub("balance", "units")
      .sub("requires_new: true", "")
      .sub("increment!(:units, 4)", "increment!(:units)")
      .sub("eq(5)", "eq(2)")

    model = extract(text).fetch("model")
    assert_equal [[["begin"],["db_add","debit.units",-4],["db_add","credit.units",1],["commit"]]], model.fetch("threads")
  end

  def test_worker_exception_rolls_back_nested_savepoint
    Dir.mktmpdir do |dir|
      text = source.sub(
        "credit.increment!(:balance, 4)",
        "credit.increment!(:balance, 4); raise TypeError"
      )

      result = RailsFormal::GenAudit.schedule(extract(text).fetch("model"), dir, 5000)
      assert_equal "worker_exception",result["reason"]
      assert_equal "reproduced",result.dig("sqlite_replay","status")
      assert_equal({"debit.balance"=>10,"credit.balance"=>1},result.dig("sqlite_replay","db"))
      assert_equal "proved",result.dig("transaction_certificate","status")
    end
  end

  def test_transaction_audit_cli
    Dir.mktmpdir do |dir|
      out = File.join(dir, "out")
      spec_path = File.join(dir, "transfer_spec.rb")
      File.write(spec_path, source)

      capture_io do
        assert_equal 1, RailsFormal::GenAudit.run(["--app", dir, "--out", out])
      end

      audit = JSON.parse(File.read(File.join(out, "audit.json")))
      schedule = audit.fetch("thread_schedules").first
      assert_equal "unknown", schedule.fetch("model_correspondence")
      result = schedule.fetch("result")
      assert_equal "proved", result.dig("transaction_agreement", "status")
      assert_equal "proved", result.dig("parametric_transaction", "status")
      assert_equal "observed", result.dig("sqlite_integer", "status")
      assert_equal "proved", result.dig("integer_guard", "status")
      symbolic=result.fetch("symbolic_transaction")
      proposals = symbolic.fetch("proposals")
      assert_equal "not_requested", proposals["status"]
      id = proposals.fetch("id")
      path = File.join(dir, "reply.json")
      File.write(path, JSON.generate({ id => { "candidates" => [{ "weights" => [1, 1], "change" => 0 }, { "weights" => [-2, -2], "change" => 0 }] } }))
      capture_io { assert_equal 1, RailsFormal::GenAudit.run(["--app", dir, "--out", out, "--transaction-candidates", path]) }
      re_read = JSON.parse(File.read(File.join(out, "audit.json")))
      assert_equal "proved", re_read.dig("thread_schedules", 0, "result", "symbolic_transaction", "proposals", "results", 0, "status")
      assert_equal "proved", re_read.dig("thread_schedules", 0, "result", "symbolic_transaction", "run_laws", "status")
      assert_equal "proved", re_read.dig("thread_schedules", 0, "result", "symbolic_transaction", "guarded_laws", "status")
      groups = re_read.dig("thread_schedules", 0, "result", "symbolic_transaction", "law_groups")
      assert_equal 1, groups.fetch("distinct_up_to_scaling")
      basis = re_read.dig("thread_schedules", 0, "result", "symbolic_transaction", "law_basis")
      assert_equal [0], basis.fetch("basis_indices")
      assert_equal [2, 1], basis.dig("relations", 0, "coefficients")
      assert_equal [1, -2], groups.dig("groups", 0, "multipliers")
      assert_equal "proved",symbolic["status"],symbolic["diagnostic"]
      assert_equal ["debit.balance","credit.balance"], symbolic["variables"]
      assert_equal "integer_model",symbolic["scope"]
      assert_equal "proved", symbolic.dig("conservation","status")
      assert_equal({"debit.balance"=>1,"credit.balance"=>1}, symbolic.fetch("conservation").fetch("candidates").first.fetch("weights"))
      assert_equal "checked", result.fetch("status")
      assert_equal "proved", result.dig("certificate", "status")
    end
  end

  def test_conservation_basis_differential
    values = [-5, -2, 1, 3, 6]

    values.product(values).each do |x, y|
      trees = {
        'a' => ['+', ['var', 0], ['lit', x]],
        'ignored' => ['var', 1],
        'b' => ['+', ['var', 2], ['lit', y]]
      }

      vector, = RailsFormal::GenTransactionInvariants.basis(trees)

      assert_operator vector.first, :>, 0
      assert_equal 0, vector[1]
      assert_equal 0, vector[0] * x + vector[2] * y
      assert_equal 1, vector.map(&:abs).reduce(&:gcd)
      assert_equal ['a', 'ignored', 'b'], trees.keys
    end
  end

  def test_proposal_binding
    entry = extract(source)
    model = entry.fetch("model")
    trees = entry.fetch("transaction_expressions")
    base = RailsFormal::GenTransactionProof.generate(model, trees).first

    mod = RailsFormal::GenTransactionProposal
    model["final"]["db"]["credit.balance"] = 99
    id = mod.request(model, trees).fetch("id")
    options = {
      transaction_candidates: {
        id => { "candidates" => [{ "weights" => [1, 1], "change" => 0 }] }
      }
    }

    Dir.mktmpdir do |dir|
      assert_equal "model_mismatch", mod.analyze(dir, model, trees, base, options)["reason"]
    end
  end

  def test_unasserted_transaction_field
    text = source.sub("expect(credit.reload.balance).to eq(5)", "")
    entry = extract(text)
    model = entry.fetch("model")
    trees = entry.fetch("transaction_expressions")

    assert_equal({ "debit.balance" => 6 }, model.dig("final", "db"))

    Dir.mktmpdir do |dir|
      proof = RailsFormal::GenTransactionAgreement.generate(model, trees)
      assert_equal "proved", RailsFormal::GenAudit.verify(dir, "all.lean", proof)["status"]
    end

    trees["credit.balance"] = ["lit", 999]
    Dir.mktmpdir do |dir|
      proof = RailsFormal::GenTransactionProof.generate(model, trees).first
      assert_equal "proved", RailsFormal::GenAudit.verify(dir, "all.lean", proof)["status"]
      proof = RailsFormal::GenTransactionAgreement.generate(model, trees)
      assert_equal "unknown", RailsFormal::GenAudit.verify(dir, "all.lean", proof)["status"]
    end
  end

  def test_parametric_agreement
    entry = extract(dependent_source)
    model = entry.fetch("model")
    trees = entry.fetch("transaction_expressions")
    deltas = entry.fetch("transaction_deltas")
    mod = RailsFormal::GenParametricTransaction

    Dir.mktmpdir do |dir|
      proof = mod.generate(model, trees, deltas)
      refute_nil proof
      assert_includes proof, "theorem allInitialStates"
      check = RailsFormal::GenAudit.verify(dir, "parametric.lean", proof)
      assert_equal "proved", check["status"], check["diagnostic"]

      changed_deltas = deltas.dup.tap { |a| a[-1] = ["lit", 16] }
      changed_proof = mod.generate(model, trees, changed_deltas)
      refute_nil changed_proof
      changed_check = RailsFormal::GenAudit.verify(dir, "parametric.lean", changed_proof)
      assert_equal "unknown", changed_check["status"]

      assert_nil mod.generate(model, trees, deltas.drop(1))
      model.fetch('threads').first.select { |cmd| cmd.first == 'db_add' }.last[2] = 15
      stale = mod.generate(model, trees, deltas)
      refute_nil stale
      assert_equal 'unknown', RailsFormal::GenAudit.verify(dir, 'stale.lean', stale)['status']
    end
  end

  def test_transaction_agreement
    entry = extract(dependent_source)
    model = entry.fetch("model")
    trees = entry.fetch("transaction_expressions")
    mod = RailsFormal::GenTransactionAgreement

    Dir.mktmpdir do |dir|
      proof = mod.generate(model, trees)
      refute_nil proof
      check = RailsFormal::GenAudit.verify(dir, "agreement.lean", proof)
      assert_equal "proved", check["status"], check["diagnostic"]

      model.fetch("threads").first.select { |cmd| cmd.first == "db_add" }.last[2] = 15
      changed_proof = mod.generate(model, trees)
      refute_nil changed_proof
      refute_equal proof, changed_proof
      changed_check = RailsFormal::GenAudit.verify(dir, "agreement.lean", changed_proof)
      assert_equal "unknown", changed_check["status"]

      model.fetch("threads").first.delete(["release"])
      assert_nil mod.generate(model, trees)
    end
  end

  def test_active_record_overflow
    require "open3"

    Dir.mktmpdir do |dir|
      code = active_record_prelude.sub("table.integer :balance", "table.integer :balance, limit: 8") + <<~'RUBY'
        RSpec.describe Account do
          [2**63 - 1, -(2**63)].each do |v|
            it do
              a = Account.create!(balance: v)
              expect { Account.transaction { a.increment!(:balance, v <=> 0) } }.to raise_error(ActiveModel::RangeError)
              expect(a.reload.balance).to eq(v)
            end
          end
        end
      RUBY

      stdout, stderr, status = Open3.capture3(RbConfig.ruby, "-e", code, chdir: dir)
      assert status.success?, "#{stdout}\n#{stderr}"
      assert_includes stdout, "2 examples, 0 failures"
    end
  end

  def test_guarded_laws
    mod = RailsFormal::GenGuardedLaws
    joint = {
      "status" => "proved",
      "candidates" => [
        { "weights" => [1, 1], "change" => 0 },
        { "weights" => [2, 1], "change" => -4 }
      ]
    }

    Dir.mktmpdir do |dir|
      result = mod.check(dir, extract(source), joint)
      assert_equal "proved", result["status"], result.inspect

      unsafe = source
        .sub("balance: 1)", "balance: 9223372036854775804)")
        .sub("eq(5)", "eq(9223372036854775808)")
      refute_nil extract(unsafe)
      assert_equal "unknown", mod.check(dir, extract(unsafe), joint)["status"]

      wrong_change = Marshal.load(Marshal.dump(joint))
      wrong_change["candidates"][1]["change"] = -3
      assert_equal "unknown", mod.check(dir, extract(source), wrong_change)["status"]

      unknown_joint = { "status" => "unknown", "candidates" => [] }
      assert_equal "unknown", mod.check(dir, extract(source), unknown_joint)["status"]
    end
  end

  def test_integer_guard
    entry = extract(source)
    code = RailsFormal::GenIntegerGuard.generate(entry)
    original = code
    code += <<~LEAN

      example : safeInputs (-9223372036854775804) 9223372036854775803 = true := by decide
      example : safeInputs (-9223372036854775805) 9223372036854775803 = false := by decide
      example : safeInputs (-9223372036854775804) 9223372036854775804 = false := by decide
    LEAN

    inputs = [-(2**63), -(2**63)+4, 0, 2**63-1].product([-(2**63), 0, 2**63-5, 2**63-1])
    inputs.each do |a, b|
      model = Marshal.load(Marshal.dump(entry.fetch("model")))
      db_keys = model["db"].keys
      model["db"] = db_keys.zip([a, b]).to_h
      model["final"]["db"] = db_keys.zip([a-4, b+4]).to_h
      observed = RailsFormal::GenSqliteInteger.replay(model)
      safe = observed["status"] == "observed"
      assert_equal "sqlite_promotion", observed["reason"] unless safe
      code += "example : safeInputs (#{a}) (#{b}) = #{safe} := by decide\n"
    end

    Dir.mktmpdir do |dir|
      result = RailsFormal::GenAudit.verify(dir, "guard.lean", code)
      assert_equal "proved", result["status"], result.inspect

      forged = original.sub(/^  \(\[.*\] : List Int\)\.all inInt64$/, "  true")
      refute_equal original, forged
      forged_result = RailsFormal::GenAudit.verify(dir, "guard.lean", forged)
      assert_equal "unknown", forged_result["status"]
    end
  end

  def test_sqlite_integer_bounds
    mod = RailsFormal::GenSqliteInteger
    min = -(2**63)
    max = (2**63) - 1

    build = lambda do |start, delta|
      {
        "db" => { "n" => start },
        "threads" => [[
          ["begin"],
          ["savepoint"],
          ["db_add", "n", delta],
          ["db_add", "n", -delta],
          ["release"],
          ["commit"]
        ]],
        "final" => { "db" => { "n" => start } }
      }
    end

    Dir.mktmpdir do |dir|
      [
        [max, 1],
        [min, -1]
      ].each do |start, delta|
        safe = build.call(start - delta, delta)
        result = mod.check(dir, safe)
        assert_equal "observed", result["status"]
        assert_equal "proved", result.dig("bounds", "status")

        unsafe = build.call(start, delta)
        result = mod.check(dir, unsafe)
        assert_equal "unknown", result["status"]
        assert_equal "sqlite_promotion", result["reason"]
        assert_equal 2, result["step"]
        assert_equal "real", result["storage"]

        audit = RailsFormal::GenAudit.verify(
          dir,
          "unsafe.lean",
          mod.certificate(unsafe)
        )
        assert_equal "unknown", audit["status"]
      end

      assert_equal "initial_range", mod.check(dir, build.call(max + 1, 1))["reason"]
      assert_equal "delta_range", mod.check(dir, build.call(0, max + 1))["reason"]
    end
  end

  def test_law_basis
    mod = RailsFormal::GenLawBasis
    vectors = [[2, 0, -8], [0, 3, 12], [1, 1, 0], [1, -1, -8], [0, 0, 1]]

    d = mod.decompose(vectors)
    assert_equal [0, 1, 4], d.fetch('basis_indices')
    assert_equal [
      { 'index' => 2, 'coefficients' => [-3, -2, 6, 0, 0] },
      { 'index' => 3, 'coefficients' => [-3, 2, 0, 6, 0] }
    ], d.fetch('relations')

    Dir.mktmpdir do |dir|
      source = mod.certificate(vectors, d) + mod.independence(vectors, d.fetch("basis_indices"))
      result = RailsFormal::GenAudit.verify(dir, 'relation.lean', source)
      assert_equal 'proved', result.fetch('status'), result.inspect

      dependent = mod.certificate(vectors, d) + mod.independence(vectors, [0, 1, 2])
      rejected = RailsFormal::GenAudit.verify(dir, "dependent.lean", dependent)
      assert_equal "unknown", rejected.fetch("status")

      vectors[2][2] = 1
      mutated_source = mod.certificate(vectors, d)
      mutated_result = RailsFormal::GenAudit.verify(dir, 'relation.lean', mutated_source)
      assert_equal 'unknown', mutated_result.fetch('status')
    end
  end

  def test_law_groups
    unknown = { "status" => "unknown", "candidates" => [] }
    assert_nil RailsFormal::GenLawGroups.summarize(unknown)

    joint = {
      "status" => "proved",
      "candidates" => [
        { "weights" => [0, -4, 2], "change" => 8 },
        { "weights" => [0, 6, -3], "change" => -12 },
        { "weights" => [0, 6, -3], "change" => 0 },
        { "weights" => [0, 6, -3], "change" => -11 }
      ]
    }

    assert_equal(
      {
        "distinct_up_to_scaling" => 3,
        "groups" => [
          {
            "weights" => [0, 2, -1],
            "change" => -4,
            "indices" => [0, 1],
            "multipliers" => [-2, 3]
          },
          {
            "weights" => [0, 2, -1],
            "change" => 0,
            "indices" => [2],
            "multipliers" => [3]
          },
          {
            "weights" => [0, 6, -3],
            "change" => -11,
            "indices" => [3],
            "multipliers" => [1]
          }
        ]
      },
      RailsFormal::GenLawGroups.summarize(joint)
    )
  end

  def test_transaction_proposals
    entry = extract(source)
    model = entry.fetch("model")
    trees = entry.fetch("transaction_expressions")
    base = RailsFormal::GenTransactionProof.generate(model, trees).first

    mod = RailsFormal::GenTransactionProposal
    req = mod.request(model, trees)
    refute_includes mod.prompt(req), "debit.balance"

    reply = {
      "candidates" => [
        { "weights" => [1, 1], "change" => 0 },
        { "weights" => [2, 1], "change" => -4 },
        { "weights" => [1, 2], "change" => 0 },
        { "weights" => [0, 0], "change" => 0 },
        { "weights" => ["sorry", 1], "change" => 0 }
      ]
    }

    Dir.mktmpdir do |dir|
      result = mod.analyze(
        dir,
        model,
        trees,
        base,
        transaction_candidates: { req.fetch("id") => reply }
      )

      assert_equal %w[proved proved unknown unknown unknown],
                   result.fetch("results").map { |r| r.fetch("status") }
      refute File.exist?(File.join(dir, "proposal_4.lean"))
      joint = RailsFormal::GenTransactionRunLaws.check(dir, entry, result)
      assert_equal "proved", joint.fetch("status"), joint.inspect
      assert_equal reply.fetch("candidates").first(2), joint.fetch("candidates")

      tampered = Marshal.load(Marshal.dump(result))
      tampered.fetch("results").first.fetch("candidate")["change"] = 1
      assert_equal "unknown", RailsFormal::GenTransactionRunLaws.check(dir, entry, tampered).fetch("status")

      empty = Marshal.load(Marshal.dump(result))
      empty["results"] = []
      assert_equal "unknown", RailsFormal::GenTransactionRunLaws.check(dir, entry, empty).fetch("status")

      mutated_model = Marshal.load(Marshal.dump(model))
      mutated_model["final"]["db"]["credit.balance"] = 18

      mutated_result = mod.analyze(
        dir,
        mutated_model,
        trees,
        base,
        transaction_candidates: { req.fetch("id") => reply }
      )
      assert_equal "unknown", mutated_result.fetch("status")
      assert_equal "missing_proposal", mutated_result.fetch("reason")
    end
  end

  def test_weighted_conservation
    text = source.sub("credit.increment!(:balance, 4)", "credit.increment!(:balance, 8)").sub("eq(5)", "eq(9)")
    entry = extract(text)
    code, _, laws = RailsFormal::GenTransactionProof.generate(
      entry.fetch("model"),
      entry.fetch("transaction_expressions")
    )

    assert_equal [
      { "theorem" => "conserved0", "weights" => { "debit.balance" => 2, "credit.balance" => 1 } }
    ], laws
    Dir.mktmpdir do |dir|
      check = RailsFormal::GenAudit.verify(dir, "laws.lean", code)
      assert_equal "proved", check["status"], check["diagnostic"]

      forged = code.sub(/^theorem conserved0 .*$/) do |line|
        line.sub("(2) * x0", "(1) * x0")
      end
      refute_equal code, forged
      assert_equal "unknown", RailsFormal::GenAudit.verify(dir, "bad.lean", forged)["status"]
    end
  end

  def test_accidental_conservation
    text = source.sub(
      "credit.increment!(:balance, 4)",
      "credit.increment!(:balance, debit.balance - 2)"
    )
    entry = extract(text)
    code, _, laws = RailsFormal::GenTransactionProof.generate(
      entry.fetch("model"),
      entry.fetch("transaction_expressions")
    )

    assert_empty laws
    Dir.mktmpdir do |dir|
      check = RailsFormal::GenAudit.verify(dir, "laws.lean", code)
      assert_equal "proved", check["status"], check["diagnostic"]
    end
  end

  def test_independent_conservation
    text = <<~RUBY
      RSpec.describe do
        it do
          a = Ledger.create!(units: 3)
          b = Ledger.create!(units: 3)
          c = Ledger.create!(units: 3)
          d = Ledger.create!(units: 3)
          Ledger.transaction do
            saved = a.units
            a.decrement!(:units, saved)
            b.increment!(:units, saved)
            c.decrement!(:units, 2)
            d.increment!(:units, 2)
          end
          expect(a.reload.units).to eq(0)
          expect(b.reload.units).to eq(6)
          expect(c.reload.units).to eq(1)
          expect(d.reload.units).to eq(5)
        end
      end
    RUBY

    entry = extract(text)
    code, _, laws = RailsFormal::GenTransactionProof.generate(
      entry.fetch("model"),
      entry.fetch("transaction_expressions")
    )
    assert_equal(
      [{"a.units" => 1, "b.units" => 1}, {"c.units" => 1, "d.units" => 1}],
      laws.map { |law| law.fetch("weights") }
    )

    Dir.mktmpdir do |dir|
      check = RailsFormal::GenAudit.verify(dir, "multi.lean", code)
      assert_equal "proved", check["status"], check["diagnostic"]
    end
  end

  def test_symbolic_nesting
    text = source.sub('debit.decrement!(:balance, 4)', 'saved = 4; ' + ('saved = saved + 0; ' * 105) + 'debit.decrement!(:balance, saved)')
    entry = extract(text)
    assert_nil entry.fetch('transaction_expressions').fetch('debit.balance')
    assert JSON.generate(entry)
    assert_equal extract(source).fetch('model'), entry.fetch('model')
  end

  def test_symbolic_limit
    source = self.source.sub(
      "debit.decrement!(:balance, 4)",
      <<~RUBY.strip
        saved = debit.balance - debit.balance
        #{("saved = saved + saved\n" * 9).rstrip}
        debit.decrement!(:balance, saved + 4)
      RUBY
    )
    entry = extract(source)
    model = entry.fetch("model")

    assert_equal extract(self.source).fetch("model"), model
    assert_nil entry.fetch("transaction_expressions").fetch("debit.balance")
    assert_nil RailsFormal::GenTransactionProof.generate(
      model,
      entry.fetch("transaction_expressions")
    )
  end

  def test_symbolic_product
    text = source
      .sub("credit.increment!(:balance, 4)", "credit.increment!(:balance, debit.balance * credit.balance)")
      .sub("eq(5)", "eq(7)")
    entry = extract(text)
    trees = entry.fetch("transaction_expressions")
    assert_equal({ [0, 1] => 1, [1] => -3 }, RailsFormal::GenTransactionPolynomial.normalize(trees.fetch("credit.balance")))

    code = RailsFormal::GenTransactionProof.generate(entry.fetch("model"), trees).first
    Dir.mktmpdir do |dir|
      check = RailsFormal::GenAudit.verify(dir, "product.lean", code)
      assert_equal "proved", check["status"], check["diagnostic"]
    end

    trees["credit.balance"] = nil
    assert_nil RailsFormal::GenTransactionProof.generate(entry.fetch("model"), trees)
  end

  def test_symbolic_specialization
    entry = extract(dependent_source)
    model = entry.fetch("model")
    trees = entry.fetch("transaction_expressions")
    code, formulas = RailsFormal::GenTransactionProof.generate(model, trees)

    assert_equal({ [] => 6 }, RailsFormal::GenTransactionPolynomial.normalize(trees.fetch("debit.balance")))
    assert_equal({ [] => 6, [0] => 1, [1] => 1 },
      RailsFormal::GenTransactionPolynomial.normalize(trees.fetch("credit.balance")))

    Dir.mktmpdir do |dir|
      assert_equal "proved", RailsFormal::GenAudit.verify(dir, "positive.lean", code).fetch("status")

      altered_model = Marshal.load(Marshal.dump(model))
      altered_model["final"]["db"]["credit.balance"] = 18
      altered_code, = RailsFormal::GenTransactionProof.generate(altered_model, trees)
      refute_equal code, altered_code

      assert_equal "unknown", RailsFormal::GenAudit.verify(dir, "altered.lean", altered_code).fetch("status")
    end
  end

  def test_amount_scope
    text = source.sub("debit = Account", "amount = (2 + 2); debit = Account")
      .sub("debit.decrement!(:balance, 4)", "debit.decrement!(:balance, amount); amount = amount + 3")
      .sub("credit.increment!(:balance, 4)", "credit.increment!(:balance, amount)")
      .sub("eq(5)", "eq(8)")

    assert_equal [["db_add", "debit.balance", -4], ["db_add", "credit.balance", 7]],
      extract(text).fetch("model").fetch("threads").first.select { |op| op.first == "db_add" }

    assert_nil extract(text.sub("amount = (2 + 2)", "amount = unknown()"))
  end

  def dependent_source
    source
      .sub("debit.decrement!(:balance, 4)", "saved = debit.balance - 6; debit.decrement!(:balance, saved)")
      .sub("credit.increment!(:balance, 4)", "credit.increment!(:balance, saved + debit.reload.balance * 2)")
      .sub("eq(5)", "eq(17)")
  end

  def test_dependent_updates_are_checked_and_proved
    entry = extract(dependent_source)
    refute_nil entry
    assert_equal "unknown", entry.fetch("model_correspondence")
    model = entry.fetch("model")
    assert_equal(
      {
        "threads" => [[
          ["begin"],
          ["db_add", "debit.balance", -4],
          ["savepoint"],
          ["db_add", "credit.balance", 16],
          ["release"],
          ["commit"]
        ]],
        "db" => { "debit.balance" => 10, "credit.balance" => 1 },
        "final" => {
          "db" => { "debit.balance" => 6, "credit.balance" => 17 }
        }
      },
      model
    )

    Dir.mktmpdir do |dir|
      result = RailsFormal::GenAudit.schedule(model, dir, 5000)
      assert_equal "checked", result.fetch("status")
      assert_equal "proved", result.dig("certificate", "status")
    end
  end

  def test_rejects_unsupported_dependent_updates
    invalid_sources = [
      dependent_source.sub("saved + debit.reload.balance * 2", "saved.call"),
      dependent_source.sub("debit.reload.balance", "debit&.reload.balance"),
      dependent_source.sub("credit.increment!(:balance", "credit.increment!(:unknown_field"),
      dependent_source.sub("saved = debit.balance - 6", "debit = debit.balance - 6"),
      dependent_source.sub("credit.increment!(:balance, saved + debit.reload.balance * 2)", "credit.increment!(:balance, *[saved])")
    ]

    invalid_sources.each do |text|
      refute_equal dependent_source, text
      assert_nil extract(text)
    end
  end

  def test_insert_evidence
    require "sqlite3"
    raw = SQLite3::Database.new(":memory:")
    raw.execute('CREATE TABLE inventory (id INTEGER PRIMARY KEY, units INTEGER, label TEXT)')
    sql = 'INSERT INTO "inventory" ("units", "label") VALUES (?, ?) RETURNING "id"'
    raw.execute(sql, [17, "x"])

    conn = Object.new
    conn.instance_variable_set(:@raw_connection, raw)
    payload = { connection: conn, sql: sql, type_casted_binds: [17, "x"] }
    mod = RailsFormal::GenTransactionInsert

    assert_equal(
      {
        "units" => [
          RailsFormal::GenDbDelta.digest(17),
          RailsFormal::GenDbDelta.digest("inventory", "units", "id", 1)
        ]
      },
      mod.fields(payload, "inventory")
    )

    assert_nil mod.fields(payload, "other_inventory")
    assert_nil mod.fields(payload.merge(sql: "#{sql}; SELECT 1"), "inventory")
    assert_nil mod.fields(payload.merge(type_casted_binds: [17]), "inventory")
    assert_nil mod.fields(
      payload.merge(sql: 'INSERT INTO "inventory" ("units", "units") VALUES (?, ?) RETURNING "id"'),
      "inventory"
    )
  ensure
    raw&.close
  end

  def test_active_record_projection_with_fixture_metadata
    require "open3"
    require "tmpdir"

    prelude = <<~RUBY
      require "active_record"

      ActiveRecord::Base.establish_connection(adapter: "sqlite3", database: ":memory:")
      ActiveRecord::Schema.define do
        create_table :accounts do |table|
          table.integer :balance
        end
      end

      class Account < ActiveRecord::Base
      end
    RUBY

    Dir.mktmpdir do |dir|
      spec_dir = File.join(dir, "spec")
      Dir.mkdir(spec_dir)
      spec_path = File.join(spec_dir, "transfer_spec.rb")
      File.write(spec_path, prelude + "\n" + source)

      scan = RailsFormal::GenSourceAudit.new
      scan.scan(File.binread(spec_path), "spec/transfer_spec.rb")
      unit = scan.units.first
      entry = unit.fetch("thread_models").first

      doc, code = RailsFormal::GenRuntime.execute(
        dir,
        spec_dir,
        audit: true,
        db_deltas: true
      )
      assert_equal 0, code

      mod = RailsFormal::GenTransactionObservation
      id = doc.fetch("examples").keys.fetch(0)
      doc["example_sites"] = { id => [unit["path"], entry["line"], unit["sha256"]] }
      inserts = doc.fetch("events").select { |event| event["operation"] == "INSERT" && event["example"] == id }
      assert_equal 2, inserts.size
      [10, 1].each_with_index do |balance, i|
        inserts[i]["insert_fields"] = {
          "balance" => [
            RailsFormal::GenDbDelta.digest(balance),
            RailsFormal::GenDbDelta.digest("accounts", "balance", "id", i + 1)
          ]
        }
      end
      assert_equal "observed", mod.compare(unit, entry, doc)["status"]

      events = doc.fetch("events")
      first_update = events.find { |event| event["operation"] == "UPDATE" }
      second_update = events.select { |event| event["operation"] == "UPDATE" }.fetch(1)

      original_delta_digest = first_update["delta_digest"]
      first_update["delta_digest"] = RailsFormal::GenDbDelta.digest(-5)
      assert_equal "unknown", mod.compare(unit, entry, doc)["status"]
      first_update["delta_digest"] = original_delta_digest

      original_row_digest = first_update["row_digest"]
      first_update["row_digest"] = second_update["row_digest"]
      assert_equal "unknown", mod.compare(unit, entry, doc)["status"]
      first_update["row_digest"] = original_row_digest

      mutated = Marshal.load(Marshal.dump(doc))
      mutated["truncated"] = true
      assert_equal "unknown", mod.compare(unit, entry, mutated)["status"]

      mutated = Marshal.load(Marshal.dump(doc))
      mutated["errors"] = 1
      assert_equal "unknown", mod.compare(unit, entry, mutated)["status"]

      mutated = Marshal.load(Marshal.dump(doc))
      mutated["example_sites"][id][2] = "wrong source hash"
      assert_equal "unknown", mod.compare(unit, entry, mutated)["status"]

      mutated = Marshal.load(Marshal.dump(doc))
      mutated["events"].reject! { |event| event["operation"] == "COMMIT" }
      assert_equal "unknown", mod.compare(unit, entry, mutated)["status"]

      mutated = Marshal.load(Marshal.dump(doc))
      savepoint = mutated["events"].find { |event| event["operation"] == "SAVEPOINT" }
      savepoint["savepoint_digest"] = "corrupted"
      assert_equal "unknown", mod.compare(unit, entry, mutated)["status"]

      mutated = Marshal.load(Marshal.dump(doc))
      update = mutated["events"].find { |event| event["operation"] == "UPDATE" }
      update["affected_rows"] = 0
      assert_equal "unknown", mod.compare(unit, entry, mutated)["status"]

      mutated = Marshal.load(Marshal.dump(doc))
      updates = mutated["events"].select { |event| event["operation"] == "UPDATE" }
      updates.last["connection"] = "second"
      assert_equal "unknown", mod.compare(unit, entry, mutated)["status"]
    end
  end

  def test_signed_transfer
    require "open3"
    cases = [[10, 1], [2, 3], [0, 0], [-3, 4], [5, -2], [6, 6]]
    specs = cases.map do |a, b|
      source.sub("balance: 10)", "balance: #{a})")
        .sub("credit = Account.create!(balance: 1)", "credit = Account.create!(balance: #{b})")
        .sub("debit.decrement!(:balance, 4)", "saved = -(debit.balance * credit.balance); debit.increment!(:balance, saved)")
        .sub("credit.increment!(:balance, 4)", "credit.decrement!(:balance, +saved)")
        .sub("eq(6)", "eq(#{a - a * b})")
        .sub("eq(5)", "eq(#{b + a * b})")
    end

    entries = specs.each_with_index.map do |spec, index|
      entry = extract(spec)
      refute_nil entry
      expected = cases.fetch(index)
      assert_equal [-expected[0] * expected[1], expected[0] * expected[1]],
        entry.fetch("model").fetch("threads").first.filter_map { |op| op[2] if op.first == "db_add" }
      entry
    end

    first = entries.first
    entries.drop(1).each do |entry|
      assert_equal first.fetch("transaction_expressions"), entry.fetch("transaction_expressions")
      assert_equal first.fetch("transaction_deltas"), entry.fetch("transaction_deltas")
    end

    Dir.mktmpdir do |dir|
      code = RailsFormal::GenIntegerGuard.generate(first)
      code << <<~LEAN

        example : safeInputs 2 3 = true := by decide
        example : safeInputs 4294967296 4294967296 = false := by decide
      LEAN
      result = RailsFormal::GenAudit.verify(dir, "nonlinear.lean", code)
      assert_equal "proved", result.fetch("status"), result.inspect

      result = RailsFormal::GenTransactionRunLaws.check(
        dir,
        first,
        {"results" => [{"status" => "proved", "candidate" => {"weights" => [1, 1], "change" => 0}}]}
      )
      assert_equal "proved", result.fetch("status"), result.inspect

      stdout, stderr, status = Open3.capture3(
        RbConfig.ruby,
        "-e",
        active_record_prelude + specs.join("\n"),
        chdir: dir
      )
      assert status.success?, "#{stdout}\n#{stderr}"
      assert_match(/6 examples, 0 failures/, stdout + stderr)
    end

    assert_nil extract(specs.first.sub("+saved", "~saved"))
  end

  def active_record_prelude
    <<~RUBY
      require "active_record"
      require "rspec/autorun"

      ActiveRecord::Base.establish_connection(adapter: "sqlite3", database: ":memory:")
      ActiveRecord::Schema.define do
        create_table :accounts do |table|
          table.integer :balance
        end
      end

      class Account < ActiveRecord::Base
      end
    RUBY
  end

  def test_real_active_record
    require "open3"
    require "tmpdir"

    prelude = active_record_prelude
    Dir.mktmpdir do |dir|
      stdout, stderr, status = Open3.capture3(RbConfig.ruby, '-e', prelude + dependent_source, chdir: dir)
      assert status.success?, "RSpec run failed:\n#{stdout}\n#{stderr}"
      assert_includes stdout + stderr, '1 example, 0 failures'

      stdout, stderr, status = Open3.capture3(RbConfig.ruby, "-e", prelude + source, chdir: dir)
      assert status.success?, "RSpec run failed:\n#{stdout}\n#{stderr}"
      assert_includes stdout + stderr, "1 example"
      assert_includes stdout + stderr, "0 failures"

      stdout, stderr, status = Open3.capture3(
        RbConfig.ruby,
        "-e",
        prelude + source.sub("eq(5)", "eq(6)"),
        chdir: dir
      )
      refute status.success?, "Mutated RSpec run unexpectedly passed:\n#{stdout}\n#{stderr}"
      assert_includes stdout + stderr, "1 failure"
    end
  end

  def extract(source_text)
    scan = RailsFormal::GenSourceAudit.new
    scan.scan(source_text, "transfer_spec.rb")
    scan.units.first.fetch("thread_models", []).first
  end

  def test_extracts_transaction_model_and_proves_schedule
    entry = extract(source)
    refute_nil entry
    assert_equal "unknown", entry.fetch("model_correspondence")
    model = entry.fetch("model")
    assert_equal(
      {
        "threads" => [[
          ["begin"],
          ["db_add", "debit.balance", -4],
          ["savepoint"],
          ["db_add", "credit.balance", 4],
          ["release"],
          ["commit"]
        ]],
        "db" => { "debit.balance" => 10, "credit.balance" => 1 },
        "final" => {
          "db" => { "debit.balance" => 6, "credit.balance" => 5 }
        }
      },
      model
    )

    Dir.mktmpdir do |dir|
      result = RailsFormal::GenAudit.schedule(model, dir, 5000)
      assert_equal "checked", result.fetch("status")
      assert_equal "proved", result.dig("certificate", "status")
    end
  end

  def test_wrong_expected_value_refutes_final_state
    model = extract(source.sub("eq(5)", "eq(6)")).fetch("model")

    Dir.mktmpdir do |dir|
      result = RailsFormal::GenAudit.schedule(model, dir, 5000)
      assert_equal "refuted", result.fetch("status")
      assert_equal "final_state", result.fetch("reason")
    end
  end

  def test_rejects_unsupported_dynamic_amount
    assert_nil extract(source.sub("decrement!(:balance, 4)", "decrement!(:balance, amount)"))
  end

  def test_rejects_unknown_column
    assert_nil extract(source.sub("decrement!(:balance, 4)", "decrement!(:missing, 4)"))
  end

  def test_rejects_safe_navigation
    assert_nil extract(source.sub("debit.decrement!(:balance, 4)", "debit&.decrement!(:balance, 4)"))
  end

  def test_rejects_requires_new_false
    assert_nil extract(source.sub("requires_new: true", "requires_new: false"))
  end

  def test_rejects_extra_call
    assert_nil extract(source.sub(
      "credit.increment!(:balance, 4)",
      "debit.destroy!; credit.increment!(:balance, 4)"
    ))
  end
end

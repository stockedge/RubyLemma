# frozen_string_literal: true

require "digest"
require "json"
require "minitest/autorun"
require "rbconfig"
require "tmpdir"
require_relative "../lib/rails_formal/verification_portfolio"

# RF38.W1: systematic mutation operators for the six named defect classes on
# checked-in real artifacts, reusing MutationRunner / MutationCatalog /
# MutationCohort and the #58 structured classification.
class Rf38MutationW1Test < Minitest::Test
  P = RailsFormal::VerificationPortfolio
  ROOT = File.expand_path("..", __dir__)
  RUBY = RbConfig.ruby
  SEED = 38

  REAL_TARGETS = [
    { "file" => "rails_example/app/controllers/leave_requests_controller.rb", "kind" => "authorization" },
    { "file" => "rails_example/app/verified/authorization.rb", "kind" => "authorization" },
    { "file" => "rails_example/app/effects/leave_sql_effects.rb", "kind" => "boundary" },
    { "file" => "rails_example/app/controllers/rails_leave_requests_controller.rb", "kind" => "state" },
    { "file" => "rails_example/app/effects/leave_effects.rb", "kind" => "transaction" },
    { "file" => "rails_example/app/controllers/leave_requests_controller.rb", "kind" => "transition" },
    { "file" => "rails_example/app/effects/leave_sql_effects.rb", "kind" => "transition" }
  ].freeze

  REQUIRED_DEFECT_CLASSES = %w[
    authorization_guard_deletion
    tenant_condition_deletion
    boundary_ge_to_gt
    double_update
    commit_rollback_swap
    retry_duplication
  ].freeze

  def rel(path)
    File.expand_path(path, ROOT).sub("#{ROOT}/", "").tr("\\", "/")
  end

  def generate(seed: SEED, cohort: "known_defect", targets: REAL_TARGETS, extra: {})
    P::MutationGenerator.new(ROOT).generate({
      "seed" => seed, "cohort" => cohort, "targets" => targets,
      "allowed_missing_kinds" => ["converter"]
    }.merge(extra))
  end

  def mutated_source(mutant)
    source = File.binread(File.expand_path(mutant.fetch("file"), ROOT)).force_encoding(Encoding::UTF_8)
    assert_equal 1, source.scan(mutant.fetch("from")).length, mutant.fetch("id")
    source.sub(mutant.fetch("from"), mutant.fetch("to"))
  end

  def test_rf38_w1_generates_six_defect_classes_on_real_artifacts
    report = generate
    assert_equal "complete", report.fetch("status"), report.fetch("rejected").inspect
    mutants = report.fetch("mutants")
    refute_empty mutants

    classes = mutants.map { |mutant| mutant.fetch("defect_class") }.uniq
    REQUIRED_DEFECT_CLASSES.each do |defect_class|
      assert_includes classes, defect_class, "missing defect class #{defect_class}"
    end
    assert_includes classes, "boundary_gt_to_ge", "the >=/> boundary pair must include > to >="

    mutants.each do |mutant|
      assert_equal SEED, mutant.fetch("seed")
      assert_equal "known_defect", mutant.fetch("cohort")
      refute_nil mutant.fetch("operator")
      refute_nil mutant.dig("semantic_change", "description")
      assert_equal mutant.fetch("defect_class"), mutant.dig("semantic_change", "defect_class")
      assert_match(/\A[0-9a-f]{64}\z/, mutant.fetch("target_sha256"))
      assert_match(/\A[0-9a-f]{64}\z/, mutant.fetch("mutant_sha256"))
      source = File.binread(File.expand_path(mutant.fetch("file"), ROOT))
      assert_equal Digest::SHA256.hexdigest(source), mutant.fetch("target_sha256")
      mutated = source.dup.force_encoding(Encoding::UTF_8).sub(mutant.fetch("from"), mutant.fetch("to"))
      refute_equal source.force_encoding(Encoding::UTF_8), mutated
      assert_equal Digest::SHA256.hexdigest(mutated), mutant.fetch("mutant_sha256")
      # Every generated Ruby artifact must remain parseable after mutation.
      assert RubyVM::InstructionSequence.compile(mutated), mutant.fetch("id")
    end

    guard = mutants.find { |mutant| mutant["defect_class"] == "authorization_guard_deletion" &&
                                    mutant["file"].end_with?("leave_requests_controller.rb") }
    assert_includes guard.fetch("from"), "unless leave_allowed?"
    refute_includes guard.fetch("to"), "unless leave_allowed?"
    assert_includes guard.fetch("to"), "# [mutation] authorization guard deleted"

    tenant = mutants.find { |mutant| mutant["defect_class"] == "tenant_condition_deletion" }
    assert_equal "rails_example/app/verified/authorization.rb", tenant.fetch("file")
    assert_includes tenant.fetch("from"), "department"
    refute_equal tenant.fetch("from"), tenant.fetch("to")
    assert_match(/true/, tenant.fetch("to"))

    ge_to_gt = mutants.find { |mutant| mutant["defect_class"] == "boundary_ge_to_gt" }
    assert_includes ge_to_gt.fetch("from"), "tenure_months >= min_tenure"
    assert_includes ge_to_gt.fetch("to"), "tenure_months > min_tenure"

    gt_to_ge = mutants.find { |mutant| mutant["defect_class"] == "boundary_gt_to_ge" }
    assert_includes gt_to_ge.fetch("from"), "requested_days > 0"
    assert_includes gt_to_ge.fetch("to"), "requested_days >= 0"

    double = mutants.find { |mutant| mutant["defect_class"] == "double_update" }
    assert_includes double.fetch("from"), "owner.update!"
    assert_equal double.fetch("from"), double.fetch("to").lines.first
    assert_equal double.fetch("from"), double.fetch("to").lines.last

    swaps = mutants.select { |mutant| mutant["defect_class"] == "commit_rollback_swap" }
    assert(swaps.any? { |mutant| mutant["from"].include?("transaction_commit") &&
                                  mutant["to"].include?("transaction_rollback") })
    assert(swaps.any? { |mutant| mutant["from"].include?("transaction_rollback") &&
                                  mutant["to"].include?("transaction_commit") })

    retry_mutant = mutants.find { |mutant| mutant["defect_class"] == "retry_duplication" }
    assert_includes retry_mutant.fetch("from"), "return"
    refute_includes retry_mutant.fetch("to"), "return"
    assert_includes retry_mutant.fetch("to"), "# [mutation] retry guard deleted"
  end

  def test_rf38_w1_distinguishes_ambiguous_not_applied_and_duplicate_candidates
    ambiguous = generate(targets: [
      { "file" => "rails_example/app/controllers/rails_leave_requests_controller.rb", "kind" => "transaction" }
    ])
    assert_equal "incomplete", ambiguous.fetch("status")
    assert_empty ambiguous.fetch("mutants")
    assert(ambiguous.fetch("rejected").any? do |item|
      item["reason"] == "ambiguous" && item["operator"] == "delete_transaction_boundary" &&
        item["occurrences"].to_i == 2
    end)

    not_applied = generate(targets: [
      { "file" => "rails_example/app/models/department_name.rb", "kind" => "boundary" }
    ])
    assert_equal "incomplete", not_applied.fetch("status")
    assert_empty not_applied.fetch("mutants")
    assert_equal P::MutationGenerator::OPERATORS.fetch("boundary").length,
                 not_applied.fetch("rejected").count { |item| item["reason"] == "not_applied" }

    duplicate = generate(targets: [
      { "file" => "rails_example/app/effects/leave_sql_effects.rb", "kind" => "boundary" },
      { "file" => "rails_example/app/effects/leave_sql_effects.rb", "kind" => "boundary" }
    ])
    assert(duplicate.fetch("rejected").any? { |item| item["reason"] == "duplicate" })
  end

  def test_rf38_w1_generated_mutants_flow_through_catalog_runner_and_cohort_classification
    target = "test/fixtures/evaluation/neutral/authorization.rb"
    generated = generate(
      targets: [{ "file" => target, "kind" => "authorization", "applicable_methods" => ["normal"] }],
      extra: { "allowed_missing_kinds" => P::REQUIRED_MUTATION_KINDS - ["authorization"] }
    )
    assert_equal "complete", generated.fetch("status")
    assert_equal %w[authorization_guard_deletion tenant_condition_deletion],
                 generated.fetch("mutants").map { |mutant| mutant.fetch("defect_class") }.uniq.sort

    Dir.mktmpdir("rf38-w1-", ROOT) do |directory|
      fixture = File.expand_path(target, ROOT)
      test_file = File.join(directory, "neutral_authorization_test.rb")
      File.write(test_file, <<~RUBY)
        require "minitest/autorun"
        require #{fixture.inspect}

        class NeutralAuthorizationW1Test < Minitest::Test
          def test_manager_cannot_read_another_department
            refute NeutralAuthorization.decide(role: :manager, own_department: "hr", resource_department: "eng", archived: false, action: :read)
          end

          def test_member_cannot_read_another_department
            refute NeutralAuthorization.decide(role: :member, own_department: "hr", resource_department: "eng", archived: false, action: :read)
          end

          def test_archived_admin_cannot_approve
            refute NeutralAuthorization.decide(role: :admin, own_department: "hr", resource_department: "hr", archived: true, action: :approve)
          end
        end
      RUBY
      methods = { "normal" => { "command" => [RUBY, rel(test_file)], "adapter" => "minitest" } }
      catalog = P::MutationCatalog.expand(
        "mutants" => generated.fetch("mutants"), "required_kinds" => ["authorization"]
      )
      assert_equal "complete", catalog.fetch("status")
      assert_equal generated.fetch("mutants").length, catalog.fetch("mutants").length
      refute_empty catalog.fetch("mutants").map { |mutant| mutant["defect_class"] }.compact

      cohort = P::MutationCohort.new(ROOT, timeout_seconds: 30).run(
        mutants: catalog.fetch("mutants"), methods: methods
      )
      assert_equal "complete", cohort.fetch("status"), cohort.fetch("mutants").inspect
      catalog.fetch("mutants").each do |mutant|
        assert_equal "killed", cohort.dig("detection_matrix", "normal", mutant.fetch("id")),
                     cohort.fetch("mutants").find { |row| row["id"] == mutant["id"] }.inspect
      end
      assert_equal generated.fetch("mutants").length,
                   cohort.dig("metrics", "cohorts", "known_defect", "detected")
      assert_equal generated.fetch("mutants").length,
                   cohort.dig("metrics", "methods", "normal", "detected")
      killed = cohort.fetch("mutants").find { |row| row["defect_class"] == "tenant_condition_deletion" }
      assert_equal "assertion_failure",
                   killed.dig("methods", "normal", "structured", "failure_kind")
      refute_nil killed.fetch("defect_class")
      refute_nil killed.fetch("operator")
      assert_match(/\A[0-9a-f]{64}\z/, killed.fetch("mutant_sha256"))
      assert_equal File.binread(File.expand_path(target, ROOT)).force_encoding(Encoding::UTF_8),
                   File.binread(fixture).force_encoding(Encoding::UTF_8), "the artifact must be restored"
    end
  end
end

# frozen_string_literal: true

require "minitest/autorun"
require "digest"
require "json"
require "open3"
require "tempfile"
require "tmpdir"
require_relative "../rails_example/app/effects/rails_effect_contract"
require_relative "../tools/rspec_to_quint"

class RSpecToQuintTest < Minitest::Test
  CONVERTER = File.expand_path("../tools/rspec_to_quint.rb", __dir__)
  SCENARIO_IR_CHECK = File.expand_path("scenario_ir_check.lean", __dir__)
  SCENARIO_SPECS = %w[
    rails_example/spec/leave_approval_spec.rb
    rails_example/spec/rails_leave_approval_spec.rb
  ].freeze

  def test_repository_scenarios_convert
    stdout, stderr, status = Open3.capture3(
      "ruby", CONVERTER, "--scenario", "creates once, approves once, and replays without consuming again",
      "rails_example/spec/rails_leave_approval_spec.rb", chdir: File.expand_path("..", __dir__)
    )
    assert status.success?, stderr
    assert_includes stdout, "extractedCreateRequest(first, owner, \"retry-1\")"
    assert_includes stdout, "extractedCreateRequest(first, owner, \"model-key-first\")"
    assert_includes stdout, "extractedCreateRequest(second, owner, \"model-key-second\")"
    assert_includes stdout, "statusHistory.nth(2) == 200"
    assert_includes stdout, "var approverFirst: Employee"
    assert_includes stdout, "actor != owner, actor == manager, request.in(requestRows),"
    assert_includes stdout, "requestRows' = requestRows, requestKeyFirst' = requestKeyFirst"
    approval_action = stdout.lines.drop_while { |line| !line.include?("action approve(") }
                            .take_while { |line| !line.include?("action reject(") }.join
    refute_includes approval_action, "requestRows' = requestRows.union(Set(request))"
    assert_includes stdout, "approverSecond' = if (request == second)"
    assert_includes stdout, "var requestKeyFirst: str"
    refute_includes stdout, "Request -> Employee"
    refute_includes stdout, "Request -> str"
    expected_create_trace = RailsEffectContract.trace("create_insert_with_key").map(&:inspect).join(", ")
    assert_includes stdout, expected_create_trace
  end

  def test_repeated_conversion_is_byte_for_byte_reproducible
    root = File.expand_path("..", __dir__)
    spec = "rails_example/spec/rails_leave_approval_spec.rb"
    [
      ["--format", "json"],
      ["--format", "extraction"],
      ["--format", "quint", "--scenario", "creates once, approves once, and replays without consuming again"],
      ["--format", "proof-quint", "--scenario", "creates once, approves once, and replays without consuming again"]
    ].each do |arguments|
      first, first_error, first_status = Open3.capture3(
        "ruby", CONVERTER, *arguments, spec, chdir: root
      )
      second, second_error, second_status = Open3.capture3(
        "ruby", CONVERTER, *arguments, spec, chdir: root
      )

      assert first_status.success?, first_error
      assert second_status.success?, second_error
      assert_equal first, second, "#{arguments.join(' ')} output changed between fresh processes"
    end
  end

  def test_invalid_source_bytes_are_rejected_with_diagnostics
    root = File.expand_path("..", __dir__)
    ["\xff".b, "RSpec.describe \xff do end".b, "\x00".b].each do |bytes|
      Tempfile.create(["invalid-rspec-source", ".rb"]) do |source|
        source.binmode
        source.write(bytes)
        source.flush

        stdout, stderr, status = Open3.capture3(
          "ruby", CONVERTER, "--format", "json", source.path, chdir: root
        )

        refute status.success?, "invalid source bytes unexpectedly converted: #{stdout}"
        assert_empty stdout
        assert_match(/invalid multibyte character|no RSpec `it` examples found/, stderr)
      end
    end
  end

  def test_seeded_arbitrary_byte_sources_never_escape_as_unexpected_exceptions
    random = Random.new(20_261_205)
    accepted = 0
    rejected = 0
    Tempfile.create(["random-rspec-source", ".rb"]) do |source|
      source.binmode
      128.times do
        bytes = Array.new(random.rand(0..256)) { random.rand(0..255) }.pack("C*")
        source.rewind
        source.truncate(0)
        source.write(bytes)
        source.flush

        begin
          result = RSpecToQuint.parse(source.path)
          assert_kind_of Hash, result
          accepted += 1
        rescue RSpecToQuint::Error
          # Rejection is the expected result for unsupported or malformed input.
          rejected += 1
        end
      end
    end
    assert_equal 128, accepted + rejected
    assert_operator rejected, :>, 0
  end

  def test_proof_projection_ast_contract_rejects_changed_transitions_and_state_types
    root = File.expand_path("..", __dir__)
    spec = "rails_example/spec/rails_leave_approval_spec.rb"
    scenario = "creates once, approves once, and replays without consuming again"
    Dir.mktmpdir("quint-projection-contract") do |directory|
      source_qnt = File.join(directory, "source.qnt")
      projection_qnt = File.join(directory, "projection.qnt")
      source_ast = File.join(directory, "source.json")
      projection_ast = File.join(directory, "projection.json")
      source, error, status = Open3.capture3(
        "ruby", CONVERTER, "--format", "quint", "--scenario", scenario, spec, chdir: root
      )
      assert status.success?, error
      File.write(source_qnt, source)
      projection, error, status = Open3.capture3(
        "ruby", CONVERTER, "--format", "proof-quint", "--scenario", scenario, spec, chdir: root
      )
      assert status.success?, error
      File.write(projection_qnt, projection)

      [ [source_qnt, source_ast], [projection_qnt, projection_ast] ].each do |quint_path, ast_path|
        _stdout, stderr, parse_status = Open3.capture3(
          ENV.fetch("QUINT_BIN", "quint"), "parse", quint_path, "--out", ast_path, chdir: root
        )
        assert parse_status.success?, stderr
      end

      check = lambda do
        Open3.capture3(
          "lake", "env", "lean", "--run", "test/quint_projection_check.lean",
          "--source", source_ast, "--projection", projection_ast, chdir: root
        )
      end
      stdout, stderr, check_status = check.call
      assert check_status.success?, "#{stdout}\n#{stderr}"

      original_ast = JSON.parse(File.read(projection_ast))
      ast = JSON.parse(JSON.generate(original_ast))
      balance = ast.fetch("modules").first.fetch("declarations").find do |declaration|
        declaration["qualifier"] == "invariant" && declaration["name"] == "within_balance"
      end
      refute_nil balance
      balance.dig("expr", "args", 1)["name"] = "requestDays"
      File.write(projection_ast, JSON.generate(ast))

      stdout, stderr, check_status = check.call
      refute check_status.success?
      assert_match(/proof projection invariant AST differs/, "#{stdout}\n#{stderr}")

      ast = JSON.parse(JSON.generate(original_ast))
      approval = ast.fetch("modules").first.fetch("declarations").find do |declaration|
        declaration["name"] == "approve"
      end
      changed = false
      rewrite = lambda do |node|
        case node
        when Hash
          if node["kind"] == "app" && node["opcode"] == "assign" &&
              node.dig("args", 0, "name") == "operationHistoryCount" &&
              node.dig("args", 1, "opcode") == "iadd"
            increment = node.dig("args", 1, "args", 1)
            if increment && increment["kind"] == "int" && increment["value"] == 1
              increment["value"] = 2
              changed = true
            end
          end
          node.each_value { |value| rewrite.call(value) }
        when Array
          node.each { |value| rewrite.call(value) }
        end
      end
      rewrite.call(approval)
      assert changed, "expected an operation-history counter increment in approve"
      File.write(projection_ast, JSON.generate(ast))

      stdout, stderr, check_status = check.call
      refute check_status.success?
      assert_match(/proof projection action AST differs/, "#{stdout}\n#{stderr}")

      ast = JSON.parse(JSON.generate(original_ast))
      used = ast.fetch("modules").first.fetch("declarations").find do |declaration|
        declaration["kind"] == "var" && declaration["name"] == "used"
      end
      refute_nil used
      used.fetch("typeAnnotation")["kind"] = "str"
      File.write(projection_ast, JSON.generate(ast))
      stdout, stderr, check_status = check.call
      refute check_status.success?
      assert_match(/proof projection variable declarations differ/, "#{stdout}\n#{stderr}")
    end
  end

  def test_proof_model_uses_a_finite_state_projection_of_the_rspec_scenario
    stdout, stderr, status = Open3.capture3(
      "ruby", CONVERTER, "--format", "proof-quint", "--scenario",
      "creates once, approves once, and replays without consuming again",
      "rails_example/spec/rails_leave_approval_spec.rb", chdir: File.expand_path("..", __dir__)
    )
    assert status.success?, stderr
    assert_includes stdout, "const total: int"
    assert_includes stdout, "assume nonnegative_total = total >= 0"
    assert_includes stdout, "const requestDays: int"
    assert_includes stdout, "assume positive_request = requestDays > 0"
    refute_includes stdout, "pure val total ="
    refute_includes stdout, "pure val requestDays ="
    assert_includes stdout, "action extractedCreateRequest("
    assert_includes stdout, "action extractedApprove("
    create_dispatch = stdout.lines.find { |line| line.include?("action extractedCreateRequest(") }
    assert_equal '  action extractedCreateRequest(request: Request, actor: Employee, key: str): bool = if (request.in(requestRows)) { createRequest(request, actor, key) } else { if (used + requestDays <= total) { createRequest(request, actor, key) } else { rejectCreate(request, actor) } }',
                 create_dispatch&.chomp
    approve_dispatch = stdout.lines.find { |line| line.include?("action extractedApprove(") }
    assert_equal '  action extractedApprove(actor: Employee, request: Request): bool = if (actor == peer) { denyApproval(actor, request) } else { if (request.in(approved)) { retryApprove(actor, request) } else { if (used + requestDays <= total) { approve(actor, request) } else { reject(actor, request) } } }',
                 approve_dispatch&.chomp
    projected_action_contracts = {
      "approve" => [
        "actor == manager, request.in(requestRows)",
        "not(request.in(approved)), used + requestDays <= total",
        "used' = used + requestDays, lastStatus' = 200, approved' = approved.union(Set(request))"
      ],
      "reject" => [
        "used + requestDays > total",
        "used' = used, lastStatus' = 422, approved' = approved"
      ],
      "retryApprove" => [
        "request.in(approved)",
        "used' = used, lastStatus' = 200, approved' = approved"
      ],
      "denyApproval" => [
        "actor == peer, request.in(requestRows)",
        "used' = used, lastStatus' = 403, approved' = approved"
      ],
      "createRequest" => [
        "requestKeyFirst == key",
        "request.in(approved) == false, used + requestDays <= total",
        "lastStatus' = 201",
        "requestRows' = requestRows.union(Set(request))",
        "requestKeyFirst' = if (request == first) { key } else { requestKeyFirst }"
      ],
      "seedRequest" => [
        "not(request.in(requestRows)), request.in(approved) == false",
        "requestRows' = requestRows.union(Set(request))"
      ],
      "rejectCreate" => [
        "used + requestDays > total",
        "used' = used, lastStatus' = 422, approved' = approved",
        "requestRows' = requestRows"
      ]
    }
    projected_action_contracts.each do |action_name, fragments|
      definition = quint_action_definition(stdout, action_name)
      refute_empty definition, "missing projected action #{action_name}"
      fragments.each do |fragment|
        assert_includes definition, fragment,
                        "projected action #{action_name} lost business clause #{fragment.inspect}"
      end
    end
    assert_includes stdout, "action reject(actor: Employee, request: Request)"
    assert_includes stdout, "action retryApprove(actor: Employee, request: Request)"
    assert_includes stdout, "action denyApproval(actor: Employee, request: Request)"
    assert_includes stdout, "action rejectCreate(request: Request, actor: Employee)"
    assert_includes stdout, "requestKeyFirst' = if (request == first)"
    assert_includes stdout, "invariant approvals_match_usage"
    assert_includes stdout, "invariant approved_has_request_row"
    assert_includes stdout, "invariant observation_histories_aligned"
    assert_includes stdout, "var statusHistoryCount: int"
    refute_includes stdout, "List["
    refute_includes stdout, "var statusHistory:"
    refute_includes stdout, "run extractedScenario"
  end

  def quint_action_definition(source, name)
    lines = source.lines
    start = lines.index { |line| line.match?(/\A  action #{Regexp.escape(name)}\b/) }
    return "" unless start

    finish = ((start + 1)...lines.length).find do |index|
      lines[index].match?(/\A  (?:action|invariant|run)\b/)
    end
    lines[start...(finish || lines.length)].join
  end

  def test_conversion_is_byte_for_byte_deterministic
    root = File.expand_path("..", __dir__)
    SCENARIO_SPECS.each do |spec|
      document, stderr, status = Open3.capture3("ruby", CONVERTER, "--format", "json", spec, chdir: root)
      assert status.success?, stderr
      scenarios = JSON.parse(document).fetch("scenarios")

      scenarios.each do |scenario|
        %w[quint proof-quint json].each do |format|
          command = ["ruby", CONVERTER, "--format", format, "--scenario", scenario.fetch("name"), spec]
          first, first_error, first_status = Open3.capture3(*command, chdir: root)
          second, second_error, second_status = Open3.capture3(*command, chdir: root)
          assert first_status.success?, "#{spec} / #{scenario.fetch('name')} / #{format}: #{first_error}"
          assert second_status.success?, "#{spec} / #{scenario.fetch('name')} / #{format}: #{second_error}"
          assert_equal first, second, "#{spec} / #{scenario.fetch('name')} / #{format}"
        end
      end
    end
  end

  def test_fresh_key_rejection_keeps_the_idempotency_lookup_effect
    stdout, stderr, status = Open3.capture3(
      "ruby", CONVERTER, "--format", "quint", "--scenario",
      "rejects an over-balance request without creating a row",
      "rails_example/spec/rails_leave_approval_spec.rb", chdir: File.expand_path("..", __dir__)
    )
    assert status.success?, stderr

    reject_create = quint_action_definition(stdout, "rejectCreate")
    assert_includes reject_create,
                    'effectTrace\' = effectTrace.append("employee_read").append("transaction_begin").append("employee_read").append("request_read").append("transaction_commit")'

    expected_rejection = RailsEffectContract.trace("create_reject_with_key").map(&:inspect)
    expected_trace = (expected_rejection + expected_rejection).join(", ")
    run = stdout.lines.find { |line| line.include?("run extractedScenario1Test") }
    assert_includes run, "effectTrace == List(#{expected_trace})"
  end

  def test_quint_action_asts_match_reviewed_contracts
    root = File.expand_path("..", __dir__)
    expected = {
      "seedRequest" => "4e66378ef8411bcd6ad82cd6c50f83a27864385a60bb71159ac31a9a97bc5c77",
      "rejectCreate" => "bfeb847bfd64a77d8f80ef7c3490114e8defbe3b2883fe05403c35204caede77",
      "init" => "dd6447c1eed42c56e0f5a75046e13a727c68a1bcb74a87c53b3116c06970a9d3",
      "approve" => "421702bdcc25a28478b45e6a8fe15da937f3cb2d75ab40c6c9cffd472b869935",
      "reject" => "a077bfb8b2547f1976b86d97fa35083d89eb1fffd03f574ee775b6d033cc41ad",
      "retryApprove" => "97a430627206fd293f8c56c91c552d459184d52f7939de0ed75aa807d348d676",
      "denyApproval" => "ffa8891d81e671133f46b9247f5f683a92bda5dc62079d24d1823348ea1a625c",
      "createRequest" => "223d5453ff143bf4d2c12598dfd74cee94e02760b42f7d591c134bd7abbe12fd",
      "extractedCreateRequest" => "dfd63215e977d5b75194d729c487143e7579b777534181f64b627414750748f0",
      "extractedApprove" => "f3862780c20c893de921f70f34dd43c72e0a5e2eeab0de07a420301aaa6c9408",
      "step" => "2fa1c2e43ea6faa549a2f1c6f19858c009cc7eeb6408d4e35bf51c7e42ecfca6"
    }.freeze

    stdout, stderr, status = Open3.capture3(
      "ruby", CONVERTER, "--format", "quint", "--scenario",
      "rejects an over-balance request without creating a row",
      "rails_example/spec/rails_leave_approval_spec.rb", chdir: root
    )
    assert status.success?, stderr

    Tempfile.create(["quint-action-contract", ".qnt"]) do |source|
      source.write(stdout)
      source.flush
      ast_path = "#{source.path}.json"
      _parse_stdout, parse_stderr, parse_status = Open3.capture3(
        ENV.fetch("QUINT_BIN", "quint"), "parse", source.path, "--out", ast_path, chdir: root
      )
      assert parse_status.success?, parse_stderr

      declarations = JSON.parse(File.read(ast_path)).fetch("modules").first
                         .fetch("declarations").select { |declaration| declaration["qualifier"] == "action" }
      actual = declarations.to_h do |declaration|
        normalized = normalize_quint_ast(declaration.fetch("expr"))
        [declaration.fetch("name"), Digest::SHA256.hexdigest(JSON.generate(normalized))]
      end
      assert_equal expected.keys.sort, actual.keys.sort
      assert_equal expected, actual
    ensure
      File.delete(ast_path) if ast_path && File.exist?(ast_path)
    end
  end

  def test_generated_quint_dispatchers_are_structurally_checked_by_lean
    root = File.expand_path("..", __dir__)
    source, error, status = Open3.capture3(
      "ruby", CONVERTER, "--format", "quint", "--scenario",
      "rejects an over-balance request without creating a row",
      "rails_example/spec/rails_leave_approval_spec.rb", chdir: root
    )
    assert status.success?, error

    Tempfile.create(["lean-quint-dispatch", ".qnt"]) do |quint_file|
      quint_file.write(source)
      quint_file.flush
      ast_path = "#{quint_file.path}.json"
      _parse_output, parse_error, parse_status = Open3.capture3(
        ENV.fetch("QUINT_BIN", "quint"), "parse", quint_file.path, "--out", ast_path,
        chdir: root
      )
      assert parse_status.success?, parse_error
      ast = JSON.parse(File.read(ast_path))
      original_ast = Marshal.load(Marshal.dump(ast))

      check_stdout, check_error, check_status = Open3.capture3(
        "lake", "env", "lean", "--run", "test/quint_ast_bridge_check.lean",
        "--input", ast_path, chdir: root
      )
      assert check_status.success?, "#{check_stdout}\n#{check_error}"

      declaration = ast.fetch("modules").first.fetch("declarations").find do |candidate|
        candidate["name"] == "extractedApprove"
      end
      declaration["expr"] = { "kind" => "name", "name" => "reject" }
      File.write(ast_path, JSON.generate(ast))
      _stdout, rejected_error, rejected_status = Open3.capture3(
        "lake", "env", "lean", "--run", "test/quint_ast_bridge_check.lean",
        "--input", ast_path, chdir: root
      )
      refute rejected_status.success?
      assert_match(/extractedApprove AST differs from its Lean contract/, rejected_error)

      ast = Marshal.load(Marshal.dump(original_ast))
      approve_action = ast.fetch("modules").first.fetch("declarations").find do |candidate|
        candidate["name"] == "approve"
      end
      approve_action["expr"] = { "kind" => "name", "name" => "noop" }
      File.write(ast_path, JSON.generate(ast))
      _stdout, leaf_error, leaf_status = Open3.capture3(
        "lake", "env", "lean", "--run", "test/quint_ast_bridge_check.lean",
        "--input", ast_path, chdir: root
      )
      refute leaf_status.success?
      assert_match(/leaf action AST differs from its Lean state-transition contracts/, leaf_error)

      ast = Marshal.load(Marshal.dump(original_ast))
      approve_action = ast.fetch("modules").first.fetch("declarations").find do |candidate|
        candidate["name"] == "approve"
      end
      body = approve_action.dig("expr", "expr", "args", 3, "args", 1)
      assert_equal "actionAll", body["opcode"]
      body.fetch("args") << {
        "kind" => "app", "opcode" => "assign", "args" => [
          { "kind" => "name", "name" => "used" },
          { "kind" => "int", "value" => 0 }
        ]
      }
      File.write(ast_path, JSON.generate(ast))
      _stdout, assignment_error, assignment_status = Open3.capture3(
        "lake", "env", "lean", "--run", "test/quint_ast_bridge_check.lean",
        "--input", ast_path, chdir: root
      )
      refute assignment_status.success?
      assert_match(/missing, extra, or changed business-state assignments/, assignment_error)

      ast = Marshal.load(Marshal.dump(original_ast))
      approve_action = ast.fetch("modules").first.fetch("declarations").find do |candidate|
        candidate["name"] == "approve"
      end
      changed_effect = false
      rewrite_effect = lambda do |node|
        case node
        when Hash
          if node["kind"] == "str" && node["value"] == "employee_update"
            node["value"] = "employee_delete"
            changed_effect = true
          else
            node.each_value { |value| rewrite_effect.call(value) }
          end
        when Array
          node.each { |value| rewrite_effect.call(value) }
        end
      end
      rewrite_effect.call(approve_action)
      assert changed_effect, "expected approval AST to contain the employee_update effect"
      File.write(ast_path, JSON.generate(ast))
      _stdout, effect_error, effect_status = Open3.capture3(
        "lake", "env", "lean", "--run", "test/quint_ast_bridge_check.lean",
        "--input", ast_path, chdir: root
      )
      refute effect_status.success?
      assert_match(/leaf action AST differs|missing, extra, or changed business-state assignments/,
                   effect_error)

      ast = Marshal.load(Marshal.dump(original_ast))
      approve_action = ast.fetch("modules").first.fetch("declarations").find do |candidate|
        candidate["name"] == "approve"
      end
      changed_history = false
      rewrite_history = lambda do |node|
        case node
        when Hash
          if node["kind"] == "app" && node["opcode"] == "assign" &&
              node.dig("args", 0, "name") == "statusHistory" &&
              node.dig("args", 1, "opcode") == "append"
            value = node.dig("args", 1, "args", 1)
            if value && value["kind"] == "int" && value["value"] == 200
              value["value"] = 201
              changed_history = true
            end
          end
          node.each_value { |value| rewrite_history.call(value) }
        when Array
          node.each { |value| rewrite_history.call(value) }
        end
      end
      rewrite_history.call(approve_action)
      assert changed_history, "expected approval AST to contain a status history append"
      File.write(ast_path, JSON.generate(ast))
      _stdout, history_error, history_status = Open3.capture3(
        "lake", "env", "lean", "--run", "test/quint_ast_bridge_check.lean",
        "--input", ast_path, chdir: root
      )
      refute history_status.success?
      assert_match(/missing, extra, or changed history assignments/, history_error)

      ast = Marshal.load(Marshal.dump(original_ast))
      approve_action = ast.fetch("modules").first.fetch("declarations").find do |candidate|
        candidate["name"] == "approve"
      end
      approve_action.dig("expr", "expr", "args") << {
        "kind" => "app", "opcode" => "assign", "args" => [
          { "kind" => "name", "name" => "unmodeledCounter" },
          { "kind" => "int", "value" => 1 }
        ]
      }
      File.write(ast_path, JSON.generate(ast))
      _stdout, unknown_error, unknown_status = Open3.capture3(
        "lake", "env", "lean", "--run", "test/quint_ast_bridge_check.lean",
        "--input", ast_path, chdir: root
      )
      refute unknown_status.success?
      assert_match(/assigns an unknown state field/, unknown_error)

      ast = Marshal.load(Marshal.dump(original_ast))
      approve_action = ast.fetch("modules").first.fetch("declarations").find do |candidate|
        candidate["name"] == "approve"
      end
      approve_action.dig("expr", "expr", "args") << {
        "kind" => "unsupported_future_quint_node", "payload" => "must not be erased"
      }
      File.write(ast_path, JSON.generate(ast))
      _stdout, unsupported_error, unsupported_status = Open3.capture3(
        "lake", "env", "lean", "--run", "test/quint_ast_bridge_check.lean",
        "--input", ast_path, chdir: root
      )
      refute unsupported_status.success?
      assert_match(/malformed or unsupported Quint AST syntax/, unsupported_error)

      ast = Marshal.load(Marshal.dump(original_ast))
      approve_action = ast.fetch("modules").first.fetch("declarations").find do |candidate|
        candidate["name"] == "approve"
      end
      malformed_assignment = false
      corrupt_assignment = lambda do |node|
        case node
        when Hash
          if node["kind"] == "app" && node["opcode"] == "assign" &&
              node.dig("args", 0, "kind") == "name"
            node["args"][0] = { "kind" => "app", "opcode" => "add", "args" => [] }
            malformed_assignment = true
            break
          end
          node.each_value { |value| corrupt_assignment.call(value) }
        when Array
          node.each { |value| corrupt_assignment.call(value) }
        end
      end
      corrupt_assignment.call(approve_action)
      assert malformed_assignment, "expected approval AST to contain a state assignment"
      File.write(ast_path, JSON.generate(ast))
      _stdout, malformed_error, malformed_status = Open3.capture3(
        "lake", "env", "lean", "--run", "test/quint_ast_bridge_check.lean",
        "--input", ast_path, chdir: root
      )
      refute malformed_status.success?
      assert_match(/malformed or unsupported Quint AST syntax/, malformed_error)

      ast = Marshal.load(Marshal.dump(original_ast))
      approve_action = ast.fetch("modules").first.fetch("declarations").find do |candidate|
        candidate["name"] == "approve"
      end
      unsupported_opcode = false
      replace_opcode = lambda do |node|
        case node
        when Hash
          if node["kind"] == "app" && node["opcode"] == "ilte"
            node["opcode"] = "futureComparison"
            unsupported_opcode = true
            break
          end
          node.each_value { |value| replace_opcode.call(value) }
        when Array
          node.each { |value| replace_opcode.call(value) }
        end
      end
      replace_opcode.call(approve_action)
      assert unsupported_opcode, "expected approval AST to contain the balance comparison"
      File.write(ast_path, JSON.generate(ast))
      _stdout, opcode_error, opcode_status = Open3.capture3(
        "lake", "env", "lean", "--run", "test/quint_ast_bridge_check.lean",
        "--input", ast_path, chdir: root
      )
      refute opcode_status.success?
      assert_match(/malformed or unsupported Quint AST syntax/, opcode_error)

      ast = Marshal.load(Marshal.dump(original_ast))
      approve_action = ast.fetch("modules").first.fetch("declarations").find do |candidate|
        candidate["name"] == "approve"
      end
      approve_action.dig("expr", "expr", "args").unshift({
        "kind" => "app", "opcode" => "eq", "args" => [
          { "kind" => "name", "name" => "actor" },
          { "kind" => "name", "name" => "owner" }
        ]
      })
      File.write(ast_path, JSON.generate(ast))
      _stdout, guard_error, guard_status = Open3.capture3(
        "lake", "env", "lean", "--run", "test/quint_ast_bridge_check.lean",
        "--input", ast_path, chdir: root
      )
      refute guard_status.success?
      assert_match(/guard sequence differs from its Lean transition contract/, guard_error)

      ast = Marshal.load(Marshal.dump(original_ast))
      approve_action = ast.fetch("modules").first.fetch("declarations").find do |candidate|
        candidate["name"] == "approve"
      end
      body = approve_action.dig("expr", "expr")
      approved_branch = body.fetch("args").find do |node|
        node["kind"] == "app" && node["opcode"] == "ite" &&
          node.dig("args", 0, "opcode") == "in" &&
          node.dig("args", 0, "args", 1, "name") == "approved"
      end
      refute_nil approved_branch
      retry_branch, fresh_approval_branch = approved_branch.fetch("args").drop(1)
      misplaced_guard = fresh_approval_branch.fetch("args").find do |node|
        node["kind"] == "app" && node["opcode"] == "not" &&
          node.dig("args", 0, "opcode") == "in" &&
          node.dig("args", 0, "args", 1, "name") == "approved"
      end
      refute_nil misplaced_guard
      fresh_approval_branch.fetch("args").delete(misplaced_guard)
      retry_branch.fetch("args").unshift(misplaced_guard)
      File.write(ast_path, JSON.generate(ast))
      _stdout, path_error, path_status = Open3.capture3(
        "lake", "env", "lean", "--run", "test/quint_ast_bridge_check.lean",
        "--input", ast_path, chdir: root
      )
      refute path_status.success?
      assert_match(/guard-to-branch paths differ from their Lean transition contract/, path_error)
    ensure
      File.delete(ast_path) if ast_path && File.exist?(ast_path)
    end
  end

  def normalize_quint_ast(value)
    case value
    when Hash
      value.reject { |key, _| key == "id" }.sort.to_h.transform_values { |child| normalize_quint_ast(child) }
    when Array
      value.map { |child| normalize_quint_ast(child) }
    else
      value
    end
  end

  def test_ruby_normalized_scenarios_are_validated_and_executed_by_lean_ir
    scenarios = SCENARIO_SPECS.flat_map do |spec|
      stdout, stderr, status = Open3.capture3("ruby", CONVERTER, "--format", "json", spec,
                                             chdir: File.expand_path("..", __dir__))
      assert status.success?, stderr
      JSON.parse(stdout).fetch("scenarios")
    end

    Tempfile.create(["rails-scenarios", ".json"]) do |file|
      file.write(JSON.generate("format" => "rails-quint-scenarios/v1", "scenarios" => scenarios))
      file.flush
      stdout, stderr, status = Open3.capture3("lake", "env", "lean", "--run", SCENARIO_IR_CHECK,
                                             "--input", file.path,
                                             chdir: File.expand_path("..", __dir__))
      assert status.success?, stderr
      results = JSON.parse(stdout).to_h { |result| [result.fetch("name"), result] }
      assert_equal scenarios.map { |scenario| scenario.fetch("name") }.sort, results.keys.sort

      scenarios.each do |scenario|
        certified = results.fetch(scenario.fetch("name"))
        observed = certified.fetch("observations")
        assert_kind_of Array, certified.fetch("effect_trace")
        refute_empty certified.fetch("effect_trace"), scenario.fetch("name")
        expected = []
        scenario.fetch("actions").each do |action|
          case action.fetch("type")
          when "approve", "create_request"
            expected << { "status" => nil, "used" => nil }
          when "expect_status"
            expected.last["status"] = action.fetch("value")
          when "expect_used"
            expected.last["used"] = action.fetch("value")
          end
        end
        assert_equal expected.length, observed.length, scenario.fetch("name")
        expected.zip(observed).each do |source, lean|
          assert_equal source.fetch("status"), lean.fetch("status") if source.fetch("status")
          assert_equal source.fetch("used"), lean.fetch("used") if source.fetch("used")
        end
      end
    end
  end

  def test_lean_run_lowering_matches_ruby_emitted_quint_run_expressions
    SCENARIO_SPECS.each do |spec|
      stdout, stderr, status = Open3.capture3("ruby", CONVERTER, "--format", "json", spec,
                                             chdir: File.expand_path("..", __dir__))
      assert status.success?, stderr
      document = JSON.parse(stdout)

      Tempfile.create(["rails-run-lowering", ".json"]) do |file|
        file.write(JSON.generate(document))
        file.flush
        rendered_stdout, rendered_stderr, rendered_status = Open3.capture3(
          "lake", "env", "lean", "--run", SCENARIO_IR_CHECK,
          "--render-runs", "--input", file.path,
          chdir: File.expand_path("..", __dir__)
        )
        assert rendered_status.success?, rendered_stderr
        rendered = JSON.parse(rendered_stdout)
        assert_equal document.fetch("scenarios").length, rendered.length

        document.fetch("scenarios").zip(rendered).each do |scenario, lowered|
          assert_equal scenario.fetch("name"), lowered.fetch("name")
          quint, converter_stderr, converter_status = Open3.capture3(
            "ruby", CONVERTER, "--scenario", scenario.fetch("name"), spec,
            chdir: File.expand_path("..", __dir__)
          )
          assert converter_status.success?, converter_stderr
          run_line = quint.lines.find { |line| line.start_with?("  run extractedScenario1Test = ") }
          refute_nil run_line, scenario.fetch("name")
          assert_equal lowered.fetch("expression"),
                       run_line.split(" = ", 2).last.strip, scenario.fetch("name")
        end
      end
    end
  end

  def test_lean_run_renderer_rejects_false_source_expectations
    stdout, stderr, status = Open3.capture3("ruby", CONVERTER, "--format", "json",
                                            SCENARIO_SPECS.last,
                                            chdir: File.expand_path("..", __dir__))
    assert status.success?, stderr
    document = JSON.parse(stdout)
    assertion = document.fetch("scenarios").first.fetch("actions")
                         .find { |action| action.fetch("type") == "expect_status" }
    assertion["value"] = assertion.fetch("value") == 200 ? 201 : 200

    Tempfile.create(["false-expectation", ".json"]) do |file|
      file.write(JSON.generate(document))
      file.flush
      _stdout, stderr, status = Open3.capture3(
        "lake", "env", "lean", "--run", SCENARIO_IR_CHECK,
        "--render-runs", "--input", file.path,
        chdir: File.expand_path("..", __dir__)
      )
      refute status.success?
      assert_match(/expected status/, stderr)
    end
  end

  def test_lean_ir_rejects_normalized_json_outside_the_finite_model
    stdout, stderr, status = Open3.capture3("ruby", CONVERTER, "--format", "json",
                                            SCENARIO_SPECS.last,
                                            chdir: File.expand_path("..", __dir__))
    assert status.success?, stderr
    document = JSON.parse(stdout)
    approval = document.fetch("scenarios").find do |scenario|
      scenario.fetch("actions").any? { |action| action.fetch("type") == "approve" }
    end
    approval.fetch("actions").find { |action| action.fetch("type") == "approve" }["actor_id"] = 12

    Tempfile.create(["invalid-rails-scenarios", ".json"]) do |file|
      file.write(JSON.generate(document))
      file.flush
      _stdout, stderr, status = Open3.capture3("lake", "env", "lean", "--run", SCENARIO_IR_CHECK,
                                               "--input", file.path,
                                               chdir: File.expand_path("..", __dir__))
      refute status.success?
      assert_match(/outside the verified Rails\/Quint subset/, stderr)
    end
  end

  def test_lean_ir_rejects_scenario_numbers_above_the_converter_limit
    stdout, stderr, status = Open3.capture3("ruby", CONVERTER, "--format", "json",
                                            SCENARIO_SPECS.last,
                                            chdir: File.expand_path("..", __dir__))
    assert status.success?, stderr
    original = JSON.parse(stdout)
    max_scenario_nat = 10**12

    cases = [
      ["total", ->(scenario) { scenario["total"] = max_scenario_nat + 1 }],
      ["request_days", ->(scenario) { scenario["request_days"] = max_scenario_nat + 1 }]
    ]
    cases.each do |field, mutate|
      document = Marshal.load(Marshal.dump(original))
      mutate.call(document.fetch("scenarios").first)

      Tempfile.create(["out-of-range-#{field}", ".json"]) do |file|
        file.write(JSON.generate(document))
        file.flush
        _stdout, error, check_status = Open3.capture3(
          "lake", "env", "lean", "--run", SCENARIO_IR_CHECK,
          "--input", file.path, chdir: File.expand_path("..", __dir__)
        )
        refute check_status.success?, "Lean accepted #{field} above #{max_scenario_nat}"
        assert_match(/outside the verified Rails\/Quint subset/, error)
      end
    end
  end

  def test_lean_ir_explicitly_rejects_unknown_action_kinds
    stdout, stderr, status = Open3.capture3("ruby", CONVERTER, "--format", "json",
                                            SCENARIO_SPECS.last,
                                            chdir: File.expand_path("..", __dir__))
    assert status.success?, stderr
    document = JSON.parse(stdout)
    scenario = document.fetch("scenarios").find do |candidate|
      candidate.fetch("actions").any? { |action| action.fetch("type") == "approve" }
    end
    scenario.fetch("actions").find { |action| action.fetch("type") == "approve" }["type"] = "destroy"

    Tempfile.create(["unsupported-action-scenario", ".json"]) do |file|
      file.write(JSON.generate(document))
      file.flush
      _stdout, stderr, status = Open3.capture3("lake", "env", "lean", "--run", SCENARIO_IR_CHECK,
                                               "--input", file.path,
                                               chdir: File.expand_path("..", __dir__))
      refute status.success?
      assert_match(/invalid or unsupported action object `destroy`/, stderr)
    end
  end

  def test_lean_ir_explicitly_rejects_extra_action_fields
    stdout, stderr, status = Open3.capture3("ruby", CONVERTER, "--format", "json",
                                            SCENARIO_SPECS.last,
                                            chdir: File.expand_path("..", __dir__))
    assert status.success?, stderr
    document = JSON.parse(stdout)
    scenario = document.fetch("scenarios").find do |candidate|
      candidate.fetch("actions").any? { |action| action.fetch("type") == "approve" }
    end
    scenario.fetch("actions").find { |action| action.fetch("type") == "approve" }["ignored"] = true

    Tempfile.create(["extra-field-scenario", ".json"]) do |file|
      file.write(JSON.generate(document))
      file.flush
      _stdout, stderr, status = Open3.capture3("lake", "env", "lean", "--run", SCENARIO_IR_CHECK,
                                               "--input", file.path,
                                               chdir: File.expand_path("..", __dir__))
      refute status.success?
      assert_match(/invalid or unsupported action object `approve`/, stderr)
    end
  end

  def test_lean_ir_explicitly_rejects_extra_scenario_and_document_fields
    stdout, stderr, status = Open3.capture3("ruby", CONVERTER, "--format", "json",
                                            SCENARIO_SPECS.last,
                                            chdir: File.expand_path("..", __dir__))
    assert status.success?, stderr
    original = JSON.parse(stdout)

    cases = [
      ["extra-scenario-field", /invalid scenario object fields/,
       ->(document) { document.fetch("scenarios").first["ignored"] = true }],
      ["extra-document-field", /invalid scenario document fields/,
       ->(document) { document["ignored"] = true }]
    ]
    cases.each do |prefix, message, mutate|
      document = Marshal.load(Marshal.dump(original))
      mutate.call(document)

      Tempfile.create([prefix, ".json"]) do |file|
        file.write(JSON.generate(document))
        file.flush
        _stdout, stderr, status = Open3.capture3("lake", "env", "lean", "--run", SCENARIO_IR_CHECK,
                                                 "--input", file.path,
                                                 chdir: File.expand_path("..", __dir__))
        refute status.success?
        assert_match(message, stderr)
      end
    end
  end

  def test_lean_ir_rejects_duplicate_scenario_titles
    stdout, stderr, status = Open3.capture3("ruby", CONVERTER, "--format", "json",
                                            SCENARIO_SPECS.last,
                                            chdir: File.expand_path("..", __dir__))
    assert status.success?, stderr
    document = JSON.parse(stdout)
    first = document.fetch("scenarios").first
    document.fetch("scenarios") << first

    Tempfile.create(["duplicate-rails-scenarios", ".json"]) do |file|
      file.write(JSON.generate(document))
      file.flush
      _stdout, stderr, status = Open3.capture3("lake", "env", "lean", "--run", SCENARIO_IR_CHECK,
                                               "--input", file.path,
                                               chdir: File.expand_path("..", __dir__))
      refute status.success?
      assert_match(/duplicate example titles/, stderr)
    end
  end

  def test_rejects_approval_after_a_create_that_was_rejected
    rejects(<<~RUBY, /cannot approve request 1 after its create was rejected/)
      RSpec.describe "approve rejected creation" do
        it "does not invent a request row" do
          initial total: 1, request_days: 2
          create_request request_id: 1, employee_id: 1, actor_id: 1, idempotency_key: "too-many"
          expect(status).to eq(422)
          approve 10, 1
          expect(status).to eq(200)
        end
      end
    RUBY
  end

  def test_rejects_create_key_collision_with_implicit_approval_fixture
    rejects(<<~RUBY, /collides with implicit request fixture 1/)
      RSpec.describe "fixture key collision" do
        it "does not reuse a fixture request key for another request" do
          initial total: 4, request_days: 1
          approve actor_id: 10, request_id: 1
          expect(status).to eq(200)
          create_request request_id: 2, employee_id: 1, actor_id: 1, idempotency_key: "fixture-1"
          expect(status).to eq(201)
        end
      end
    RUBY
  end

  def test_lean_ir_rejects_create_key_collision_with_implicit_fixture
    document = {
      "format" => "rails-quint-scenarios/v1",
      "scenarios" => [{
        "name" => "forged fixture key collision",
        "total" => 4,
        "request_days" => 1,
        "actions" => [
          { "type" => "approve", "actor_id" => 10, "request_id" => 1 },
          { "type" => "expect_status", "value" => 200 },
          { "type" => "create_request", "request_id" => 2, "employee_id" => 1,
            "actor_id" => 1, "idempotency_key" => "fixture-1" },
          { "type" => "expect_status", "value" => 201 }
        ]
      }]
    }

    Tempfile.create(["fixture-key-collision", ".json"]) do |file|
      file.write(JSON.generate(document))
      file.flush
      _stdout, stderr, status = Open3.capture3(
        "lake", "env", "lean", "--run", SCENARIO_IR_CHECK,
        "--input", file.path,
        chdir: File.expand_path("..", __dir__)
      )
      refute status.success?
      assert_match(/outside the verified Rails\/Quint subset/, stderr)
    end
  end

  def test_lean_ir_rejects_approval_after_rejected_creation
    stdout, stderr, status = Open3.capture3("ruby", CONVERTER, "--format", "json",
                                            SCENARIO_SPECS.last,
                                            chdir: File.expand_path("..", __dir__))
    assert status.success?, stderr
    document = JSON.parse(stdout)
    scenario = document.fetch("scenarios").find do |candidate|
      candidate.fetch("name") == "rejects an over-balance request without creating a row"
    end
    scenario.fetch("actions").insert(2,
      { "type" => "approve", "actor_id" => 10, "request_id" => 1 })
    scenario.fetch("actions").insert(3, { "type" => "expect_status", "value" => 200 })

    Tempfile.create(["rejected-create-approval", ".json"]) do |file|
      file.write(JSON.generate(document))
      file.flush
      _stdout, stderr, status = Open3.capture3("lake", "env", "lean", "--run", SCENARIO_IR_CHECK,
                                               "--input", file.path,
                                               chdir: File.expand_path("..", __dir__))
      refute status.success?
      assert_match(/outside the verified Rails\/Quint subset/, stderr)
    end
  end

  def test_rejects_request_ids_outside_the_proved_finite_abstraction
    rejects(<<~RUBY, /request ID 3 is outside the finite model/)
      RSpec.describe "unsupported request identity" do
        it "does not alias an unmodeled request" do
          initial total: 4, request_days: 1
          approve 10, 3
          expect(status).to eq(200)
        end
      end
    RUBY
  end

  def test_rejects_unsupported_approval_roles
    rejects(<<~RUBY, /only modeled manager ID 10 or unauthorized peer ID 11 may approve/)
      RSpec.describe "unsupported approval role" do
        it "does not map an arbitrary actor to a peer" do
          initial total: 4, request_days: 1
          approve 12, 1
          expect(status).to eq(200)
        end
      end
    RUBY
  end

  def test_rejects_expectations_without_a_preceding_operation
    rejects(<<~RUBY, /expectations must follow a supported operation/)
      RSpec.describe "expectation without operation" do
        it "cannot refer to a missing result" do
          initial total: 4, request_days: 1
          expect(status).to eq(200)
          approve 10, 1
        end
      end
    RUBY
  end

  def test_rejects_approval_before_a_request_created_later_in_the_scenario
    rejects(<<~RUBY, /cannot approve request 1 before its create operation/)
      RSpec.describe "approve before create" do
        it "requires the row to exist first" do
          initial total: 4, request_days: 1
          approve 10, 1
          expect(status).to eq(200)
          create_request request_id: 1, employee_id: 1, actor_id: 1, idempotency_key: "later"
          expect(status).to eq(201)
        end
      end
    RUBY
  end

  def test_rejection_transition_requires_an_unapproved_request_and_insufficient_balance
    stdout, stderr, status = Open3.capture3(
      "ruby", CONVERTER, "--scenario", "creates once, approves once, and replays without consuming again",
      "rails_example/spec/rails_leave_approval_spec.rb", chdir: File.expand_path("..", __dir__)
    )
    assert status.success?, stderr
    reject_action = stdout.lines.drop_while { |line| !line.include?("action reject(") }
                              .take_while { |line| line.strip != "}" }.join
    refute_empty reject_action
    assert_includes reject_action, "not(request.in(approved)), used + requestDays > total"
  end

  def test_over_balance_approval_fixture_is_seeded_without_the_request_policy_guard
    source = <<~RUBY
      RSpec.describe "over balance existing request" do
        it "rejects an over balance approval" do
          initial total: 1, request_days: 2
          approve 10, 1
          expect(status).to eq(422)
          expect(used).to eq(0)
        end
      end
    RUBY

    Tempfile.create(["over-balance-fixture", ".rb"]) do |spec|
      spec.write(source)
      spec.flush
      quint, stderr, status = Open3.capture3("ruby", CONVERTER, spec.path)
      assert status.success?, stderr
      assert_includes quint, "action seedRequest(request: Request, actor: Employee, key: str)"
      assert_includes quint, '.then(seedRequest(first, owner, "fixture-1"))'

      Tempfile.create(["over-balance-fixture", ".qnt"]) do |model|
        model.write(quint)
        model.flush
        typecheck, typecheck_error, typecheck_status = Open3.capture3(
          ENV.fetch("QUINT_BIN", "quint"), "typecheck", model.path
        )
        assert typecheck_status.success?, [typecheck, typecheck_error].join("\n")
        output, test_error, test_status = Open3.capture3(
          ENV.fetch("QUINT_BIN", "quint"), "test", "--backend=typescript", model.path,
          "--match=extractedScenario1Test"
        )
        assert test_status.success?, [output, test_error].join("\n")
      end
    end
  end

  def test_unauthorized_peer_approval_is_modeled_as_a_read_only_403
    stdout, stderr, status = Open3.capture3(
      "ruby", CONVERTER, "--scenario", "forbids a same-department member from approving a leave request",
      "rails_example/spec/rails_leave_approval_spec.rb", chdir: File.expand_path("..", __dir__)
    )
    assert status.success?, stderr
    assert_includes stdout, "type Employee = owner | manager | peer"
    assert_includes stdout, "denyApproval(actor, request)"
    assert_includes stdout, "statusHistory.nth(1) == 403"
    assert_includes stdout, 'effectTrace == List("employee_read", "transaction_begin", "employee_read", "request_read", "request_insert", "audit_insert", "transaction_commit", "request_read", "employee_read")'
  end

  def test_rejects_hooks_instead_of_silently_dropping_them
    rejects(<<~RUBY, /hooks, lets, and helper calls are unsupported/)
      RSpec.describe "unsupported hook" do
        before { @actor = 10 }
        it "approves" do
          initial total: 2, request_days: 1
          approve 10, 1
          expect(status).to eq(200)
        end
      end
    RUBY
  end

  def test_accepts_class_constant_group_titles_with_a_literal_type_metadata
    scenario_names = parse_scenario_names(<<~RUBY)
      RSpec.describe Admin::KnowledgePolicy, type: :policy do
        describe Admin::KnowledgePolicy::Scope do
          it "approves" do
            initial total: 2, request_days: 1
            approve 10, 1
            expect(status).to eq(200)
          end
        end
      end
    RUBY
    assert_equal ["Admin::KnowledgePolicy::Scope approves"], scenario_names
  end

  def test_rejects_group_metadata_that_can_change_whether_examples_run
    rejects(<<~RUBY, /group metadata other than a literal `type:` symbol is unsupported/)
      RSpec.describe KnowledgePolicy, skip: true do
        it "approves" do
          initial total: 2, request_days: 1
          approve 10, 1
          expect(status).to eq(200)
        end
      end
    RUBY
  end

  def test_rejects_group_titles_that_are_neither_string_nor_constant_literals
    rejects(<<~RUBY, /group title must be a string literal or a constant path/)
      RSpec.describe policy_class, type: :policy do
        it "approves" do
          initial total: 2, request_days: 1
          approve 10, 1
          expect(status).to eq(200)
        end
      end
    RUBY
  end

  def test_rejects_nested_group_titles_that_are_not_literals
    rejects(<<~RUBY, /group title must be a string literal or a constant path/)
      RSpec.describe "outer" do
        context described_class do
          it "approves" do
            initial total: 2, request_days: 1
            approve 10, 1
            expect(status).to eq(200)
          end
        end
      end
    RUBY
  end

  def test_rejects_uninterpreted_rspec_helper_imports_with_a_specific_reason
    rejects(<<~RUBY, /loaded setup is not interpreted/)
      require "spec_helper"
      describe "helper dependent" do
        it "approves" do
          initial total: 2, request_days: 1
          approve 10, 1
          expect(status).to eq(200)
        end
      end
    RUBY
  end

  def test_rejects_ruby_syntax_errors_with_prism_diagnostics
    rejects("RSpec.describe do\n", /unexpected end-of-input/)
  end

  def test_reports_missing_source_files_without_ruby_backtrace
    Dir.mktmpdir("missing-rspec") do |directory|
      missing_path = File.join(directory, "missing_spec.rb")
      _stdout, stderr, status = Open3.capture3("ruby", CONVERTER, missing_path)
      refute status.success?
      assert_match(/unable to read RSpec source/, stderr)
      refute_match(/Errno::ENOENT/, stderr)
      refute_match(/rspec_to_quint\.rb:\d+:in/, stderr)
    end
  end

  def test_rejects_keyword_splats_at_each_supported_dsl_boundary
    rejected = /only accepts literal keyword fields; splats and computed keys are unsupported/
    examples = [
      <<~RUBY,
        RSpec.describe "initial keyword splat" do
          it "rejects expanded input" do
            initial total: 4, request_days: 1, **defaults
            approve 10, 1
            expect(status).to eq(200)
          end
        end
      RUBY
      <<~RUBY,
        RSpec.describe "approval keyword splat" do
          it "rejects expanded input" do
            initial total: 4, request_days: 1
            approve actor_id: 10, request_id: 1, **options
            expect(status).to eq(200)
          end
        end
      RUBY
      <<~RUBY
        RSpec.describe "create keyword splat" do
          it "rejects expanded input" do
            initial total: 4, request_days: 1
            create_request request_id: 1, employee_id: 1, actor_id: 1,
              idempotency_key: "key-1", **options
            expect(status).to eq(201)
          end
        end
      RUBY
    ]

    examples.each { |source| rejects(source, rejected) }
  end

  def test_converts_nested_example_groups_when_they_add_no_untranslated_setup
    Tempfile.create(["nested-rspec-to-quint", ".rb"]) do |file|
      file.write(<<~RUBY)
        describe "outer" do
          context "nested" do
            describe "details" do
              it "approves" do
                initial total: 2, request_days: 1
                approve 10, 1
                expect(status).to eq(200)
              end
            end
          end
        end
      RUBY
      file.flush
      document = RSpecToQuint.parse(file.path)

      assert_equal ["nested details approves"], document.fetch("scenarios").map { |scenario| scenario.fetch("name") }
      assert_equal [{ "type" => "approve", "actor_id" => 10, "request_id" => 1 },
                    { "type" => "expect_status", "value" => 200 }], document.dig("scenarios", 0, "actions")
    end
  end

  def test_rejects_dynamic_values
    rejects(<<~RUBY, /expected an integer literal between 0 and 1000000000000/)
      RSpec.describe "dynamic value" do
        it "approves" do
          initial total: total, request_days: 1
          approve 10, 1
          expect(status).to eq(200)
        end
      end
    RUBY
  end

  def test_rejects_values_outside_the_rails_nat_boundary
    rejects(<<~RUBY, /expected an integer literal between 0 and 1000000000000/)
      RSpec.describe "oversized value" do
        it "does not overflow the Rails boundary" do
          initial total: 1000000000001, request_days: 1
          approve 10, 1
          expect(status).to eq(200)
        end
      end
    RUBY
  end

  def test_rejects_duplicate_keyword_fields
    rejects(<<~RUBY, /duplicate initial field `total`/)
      RSpec.describe "duplicate input" do
        it "approves" do
          initial total: 2, total: 3, request_days: 1
          approve 10, 1
          expect(status).to eq(200)
        end
      end
    RUBY
  end

  def test_rejects_duplicate_example_titles_that_make_scenario_selection_ambiguous
    rejects(<<~RUBY, /duplicate RSpec example title `approves` makes --scenario selection ambiguous/)
      RSpec.describe "duplicate titles" do
        it "approves" do
          initial total: 2, request_days: 1
          approve 10, 1
          expect(status).to eq(200)
        end

        it "approves" do
          initial total: 3, request_days: 1
          approve 10, 1
          expect(status).to eq(200)
        end
      end
    RUBY
  end

  def test_rejects_ignored_extra_arguments
    rejects(<<~RUBY, /initial accepts exactly one keyword argument set and no block/)
      RSpec.describe "extra input" do
        it "approves" do
          initial 99, total: 2, request_days: 1
          approve 10, 1
          expect(status).to eq(200)
        end
      end
    RUBY
  end

  def test_rejects_extra_matcher_arguments
    rejects(<<~RUBY, /only expect\(status\|used\)\.to eq\(literal\) is supported/)
      RSpec.describe "extra matcher input" do
        it "approves" do
          initial total: 2, request_days: 1
          approve 10, 1
          expect(status).to eq(200, "ignored description")
        end
      end
    RUBY
  end

  def test_extraction_ir_keeps_expected_and_actual_independent_and_validates_quint
    spec = "rails_example/spec/leave_approval_spec.rb"
    extraction = RSpecToQuint.extract(spec)
    assert_equal "rails-rspec-extraction/v1", extraction.fetch("format")
    assert_equal "valid", extraction.dig("validation", "status")
    assert_equal 3, extraction.dig("validation", "denominators", "examples")
    assert_operator extraction.dig("validation", "denominators", "expectations"), :>, 0

    expectation = extraction.fetch("examples").first.fetch("expectations").first
    assert_equal "eq", expectation.fetch("matcher")
    assert_equal "status", expectation.dig("actual", "source")
    assert_equal 200, expectation.dig("expected", "value")
    assert_equal "source_ast", expectation.fetch("expected_provenance")
    assert_equal "source_ast", expectation.fetch("actual_provenance")
    assert_equal true, expectation.fetch("preserved_on_failure")

    scenario_action = extraction.dig("scenarios", 0, "actions", expectation.fetch("action_index"))
    assert_equal expectation.dig("expected", "value"), scenario_action.fetch("value")
    assert_equal "valid",
                 RSpecToQuint.validate_conversion(
                   { "format" => extraction.fetch("format"), "scenarios" => extraction.fetch("scenarios") },
                   source_path: spec
                 ).fetch("status")

    # Negative 1: internally self-consistent IR that no longer matches the AST.
    altered = Marshal.load(Marshal.dump(extraction.fetch("scenarios")))
    altered.first.fetch("actions").find { |action| action.fetch("type") == "expect_status" }["value"] = 201
    validation = RSpecToQuint.validate_conversion(
      { "format" => extraction.fetch("format"), "scenarios" => altered }, source_path: spec
    )
    assert_equal "invalid", validation.fetch("status")
    assert_includes validation.fetch("issues").join(" "), "differs from source AST"

    # Negative 2: extraction expected value disagrees with the IR action.
    broken = Marshal.load(Marshal.dump(extraction))
    broken.fetch("examples").first.fetch("expectations").first.fetch("expected")["value"] = 999
    assert_equal "invalid", RSpecToQuint.validate_extraction(broken).fetch("status")
    assert_includes RSpecToQuint.validate_extraction(broken).fetch("issues").join(" "),
                    "expected value differs from IR action"

    # Negative 3: actual expression is lost, which must not silently pass.
    broken = Marshal.load(Marshal.dump(extraction))
    broken.fetch("examples").first.fetch("expectations").first.fetch("actual")["source"] = ""
    assert_equal "invalid", RSpecToQuint.validate_extraction(broken).fetch("status")
    assert_includes RSpecToQuint.validate_extraction(broken).fetch("issues").join(" "),
                    "lost its actual expression"
  end

  def test_extraction_format_fails_closed_for_unsupported_matchers
    Tempfile.create(["unsupported-extraction", ".rb"]) do |file|
      file.write(<<~RUBY)
        RSpec.describe "unsupported extraction" do
          it "does not emit a partial expectation" do
            initial total: 2, request_days: 1
            approve 10, 1
            expect(status).to match(/ok/)
          end
        end
      RUBY
      file.flush

      stdout, stderr, status = Open3.capture3(
        "ruby", CONVERTER, "--format", "extraction", file.path,
        chdir: File.expand_path("..", __dir__)
      )
      refute status.success?
      assert_empty stdout
      assert_match(/only expect\(status\|used\)\.to eq\(literal\) is supported/, stderr)
    end
  end

  def test_dsl_projection_rejects_block_matchers_instead_of_silently_dropping_them
    rejects(<<~RUBY, /expectations must follow a supported operation|only expect\(status\|used\)\.to eq\(literal\) is supported/)
      RSpec.describe "block matcher projection" do
        it "does not pretend change is projected" do
          initial total: 2, request_days: 1
          expect { approve 10, 1 }.to change { used }.from(0).to(1)
        end
      end
    RUBY
  end

  private

  def parse_scenario_names(source)
    Tempfile.create(["rspec-to-quint", ".rb"]) do |file|
      file.write(source)
      file.flush
      RSpecToQuint.parse(file.path).fetch("scenarios").map { |scenario| scenario.fetch("name") }
    end
  end

  def rejects(source, message)
    Tempfile.create(["rspec-to-quint", ".rb"]) do |file|
      file.write(source)
      file.flush
      _stdout, stderr, status = Open3.capture3("ruby", CONVERTER, file.path)
      refute status.success?
      assert_match message, stderr
    end
  end
end

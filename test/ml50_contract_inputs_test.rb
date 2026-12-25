# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/ml50/native_batch"

class ML50ContractInputsTest < Minitest::Test
  ROOT = File.expand_path("..", __dir__)
  CONTRACTS = JSON.parse(File.read(File.join(ROOT, "ml50/evidence_contracts.json"))).fetch("criteria")
  A = ML50::Adapters
  SDK = ML50::AdapterSDK
  ROWS = [-32767, -1, 0, 1, 2, 32767].repeated_permutation(2).map do |unit, qty|
    { "unit" => unit, "qty" => qty }
  end.freeze

  def input(lang, direction)
    contracts = CONTRACTS.values.select { |c| c.values_at("language", "direction") == [lang, direction] }
    assert_equal 1, contracts.length
    paths = contracts.first.fetch("required_inputs")
    assert_equal 1, paths.length
    File.read(File.join(ROOT, paths.first)).strip
  end

  %w[ruby python go typescript].each do |lang|
    define_method("test_#{lang}_contract_round_trips") do
      source = input(lang, "source_to_model")
      model = JSON.parse(input(lang, "model_to_source"))
      imported = A.parse_to_ir(lang, source, types: A::FEE_TYPES)
      emitted = A.emit_from_ir(lang, model)
      reparsed = A.parse_to_ir(lang, emitted, types: A::FEE_TYPES)
      assert_equal model.fetch("ir"), reparsed.fetch("ir")
      expressions = [source, A.emit_from_ir(lang, imported), emitted, A.emit_from_ir(lang, reparsed)]
      expected = ROWS.map do |env|
        u, q = env.values_at("unit", "qty")
        original = u * q + 7
        discounted = u * q - 2 * q + 3
        [[imported, original], [model, discounted], [reparsed, discounted]].each do |packet, value|
          observation = SDK.eval_ir(packet.fetch("ir"), env, profile_id: A.profile_for(lang))
          assert_equal({ "status" => "ok", "value" => value }, observation, env.inspect)
        end
        [original, original, discounted, discounted]
      end
      if lang == "typescript"
        filename, program = ML50::NativeBatch.program(lang, expressions, ROWS)
        Dir.mktmpdir do |dir|
          File.binwrite(File.join(dir, filename), program)
          compiler = ENV["ML50_TSC_JS"] ? [A::NODE_BIN, ENV.fetch("ML50_TSC_JS")] : ["tsc"]
          output, status = Open3.capture2e(*compiler, "--strict", "--noEmit", "--target", "ES2020", filename, chdir: dir)
          assert status.success?, output
        end
      end
      native = ML50::NativeBatch.run(lang, expressions, ROWS)
      assert_equal "ok", native.fetch("status"), native.inspect
      assert_equal expected, native.fetch("values")
      if ENV["ML50_CONTRACT_TRACE"] == "1"
        trace = { "language" => lang, "program_sha256" => native.fetch("program_sha256"),
                  "stdout_sha256" => native.fetch("commands").last.fetch("stdout_sha256"),
                  "cases" => ROWS.size, "inputs_sha256" => Digest::SHA256.hexdigest(JSON.generate(ROWS)),
                  "values_sha256" => Digest::SHA256.hexdigest(JSON.generate(native.fetch("values"))),
                  "import_sha256" => imported.fetch("sha256"), "model_sha256" => model.fetch("sha256"),
                  "reparsed_sha256" => reparsed.fetch("sha256") }
        puts "\nML50_TRACE #{JSON.generate(trace)}"
      end
    end
  end
end

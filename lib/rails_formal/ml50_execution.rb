# frozen_string_literal: true

require "json"
require "digest"
require "open3"
require "rbconfig"

module RailsFormal
  module ML50Execution
    ROOT = File.expand_path("../..", __dir__)
    LANGUAGES = %w[ruby python go typescript].freeze
    TEST = "test/ml50_contract_inputs_test.rb"
    class Failure < ArgumentError; end
    module_function

    def command(language)
      raise Failure, "unsupported execution language" unless LANGUAGES.include?(language)
      ["ruby", "tools/ml50_contract_execution.rb", language]
    end

    def run(*argv)
      output, status = Open3.capture2e(*argv, chdir: ROOT)
      raise Failure, "execution failed: #{output[0, 500]}" unless status.success?
      output.strip
    rescue SystemCallError => e
      raise Failure, e.message
    end

    def versions(language)
      require_relative "../ml50/adapters"
      a = ML50::Adapters
      result = { "ruby" => RUBY_VERSION }
      case language
      when "go"
        result["go"] = run(a::GO_BIN, "version")[/\bgo(\d+\.\d+\.\d+)\b/, 1]
      when "python"
        result["python"] = run(a::PYTHON_BIN, "--version").delete_prefix("Python ")
      when "typescript"
        tsc = ENV["ML50_TSC_JS"] ? [a::NODE_BIN, ENV.fetch("ML50_TSC_JS")] : ["tsc"]
        result["typescript"] = run(*tsc, "--version").delete_prefix("Version ")
        result["node"] = run(a::NODE_BIN, "--version").delete_prefix("v")
      end
      raise Failure, "missing runtime version" unless result.values.all? { |v| /\A\d+\.\d+\.\d+\z/.match?(v) }
      result
    end

    def clean_revision
      paths = %W[lib/ml50 lib/rails_formal/ml50_execution.rb #{TEST} tools/ml50_contract_execution.rb
                 ml50/examples ml50/evidence_contracts.json]
      unless run("git", "status", "--porcelain", "--untracked-files=all", "--", *paths).empty?
        raise Failure, "uncommitted native test inputs or code"
      end
      run("git", "rev-parse", "HEAD")
    end

    def capture(language)
      argv = command(language)
      head = clean_revision
      contracts = JSON.parse(File.read(File.join(ROOT, "ml50/evidence_contracts.json"))).fetch("criteria")
      criteria = %w[S2M M2S].to_h do |dir|
        id = "ML50.#{language.upcase}.#{dir}.C1"
        contract = contracts.fetch(id)
        paths = contract.fetch("required_inputs")
        raise Failure, "unexpected contract inputs" unless paths.size == 1
        bytes = File.binread(File.join(ROOT, paths.first)).gsub("\r\n", "\n")
        [id, { "input" => paths.first, "sha256" => Digest::SHA256.hexdigest(bytes),
               "proposition_sha256" => contract.fetch("proposition_sha256") }]
      end
      test = ["ruby", TEST, "--name", "test_#{language}_contract_round_trips", "--seed", "93"]
      output = run({ "ML50_CONTRACT_TRACE" => "1" }, RbConfig.ruby, *test.drop(1))
      traces = output.scan(/^ML50_TRACE (.+)$/).flatten
      summaries = output.scan(/^1 runs?, [1-9]\d* assertions?, 0 failures?, 0 errors?, 0 skips?$/)
      raise Failure, "missing unique native test result" unless traces.one? && summaries.one?
      trace = JSON.parse(traces.first)
      raise Failure, "unexpected native trace" unless trace["language"] == language && trace["cases"] == 36
      record = { "commit" => head, "command" => argv, "test" => test, "versions" => versions(language),
                 "criteria" => criteria, "trace" => trace }
      raise Failure, "HEAD changed during native test" unless clean_revision == head
      "#{JSON.generate(record)}\n#{summaries.first}\n"
    end
  end
end

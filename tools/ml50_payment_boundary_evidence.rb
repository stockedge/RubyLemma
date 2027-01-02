# frozen_string_literal: true

require "digest"
require_relative "../lib/rails_formal/checkout_git"
require "json"
require "open3"
require "rbconfig"
require_relative "ml50_payment_recheck" unless defined?(PaymentRecheck::Rejection)

# W95.7 G101/G102. Record local comparisons, never authorize an issue transition.
module PaymentBoundaryEvidence
  ROOT = File.expand_path("..", __dir__)
  LANGUAGES = %w[ruby rust python kotlin].freeze
  TEST = "test/ml50_payment_boundary_test.rb"
  FIXTURE = "test/fixtures/ml50/dogfood"
  RUBY_RAILS_UNMET = %w[arbitrary_rails_application_coverage_unknown
                       runtime_equivalence_outside_fixture_unknown independent_review_pending].freeze
  RUBY_RAILS_NEGATIVES = %w[bypass symbol_data_only wrong_library wrong_symbol].freeze
  RUBY_RAILS_INCOMPLETE = "comparison_or_workspace_incomplete"
  INPUTS = [TEST, "lib/rails_formal/checkout_git.rb", "tools/ml50_payment_boundary_evidence.rb", "tools/ml50_payment_packets.rb",
            "tools/ml50_payment_recheck.rb", "#{FIXTURE}/native/fee.c",
            "#{FIXTURE}/native/call_fee.py", "#{FIXTURE}/ruby/oracle.py", "#{FIXTURE}/rails_payment.rb",
            "test/fixtures/extraction_candidates/neutral_rails_app/app/services/fee_service.rb"].freeze
  module_function

  def git(*args)
    text, status = Open3.capture2e(RailsFormal::CheckoutGit::ENVIRONMENT, "git", *args, chdir: ROOT)
    raise "git failed" unless status.success?

    text.strip
  end

  def workspace_matches?(log, outputs, name)
    prefix = "#{name}/"
    rows = outputs.filter_map { |file, sha| [file.delete_prefix(prefix), sha] if file.start_with?(prefix) }
    digest = Digest::SHA256.hexdigest(JSON.generate(rows.sort))
    !rows.empty? && log.lines.map(&:strip).count("workspace #{name} #{digest}") == 1
  end

  def contracts(language, rows, calls, fiddle)
    return unless rows.is_a?(Array) && calls.is_a?(Array) && calls.eql?(fiddle)
    return unless rows.size == 4 * 752 && calls.size == rows.size + 1 && calls.last.eql?([nil, 2, nil])

    outside = []
    shared = 0
    rows.each_with_index do |row, index|
      role, amount = index.divmod(752)
      return unless row.is_a?(Array) && row.size == 6 && row.all?(Integer) && row.take(2) == [role, amount]
      # Independently check the decision even if both saved row sets agree.
      fee = amount.div(10) + (amount < 375 ? 5 : 3)
      allowed = (role == 1 || role == 2) && amount.between?(1, 750)
      approved = (role == 1 && amount.between?(1, 250)) || (role == 2 && amount.between?(1, 750))
      return unless row == [role, amount, allowed ? 1 : 0, approved ? 1 : 0, fee, approved ? amount + fee : 0]

      call = calls[index]
      if amount == 751
        return unless call.eql?([amount, 1, 0xA5A5A5A5]) && row == [role, amount, 0, 0, 78, 0]

        outside << { role: role, allowed: row[2] == 1, approved: row[3] == 1, payment_fee: row[4], net: row[5], native_status: call[1] }
      else
        return unless call.eql?([amount, 0, row[4]])

        shared += 1
      end
    end
    { consumer: "W95.2.#{language}", payment_contract: "W95.7", native_contract: "W191.1",
      shared_fee_matches: shared, range_errors: outside.size, at_751: outside }
  end

  def comparison(dir, language, record, outputs, head)
    read = lambda do |path|
      PaymentRecheck.parse(PaymentRecheck.read(dir, path, outputs.fetch(path)))
    end
    packet = read.call(record)
    return unless packet.fetch_values("id", "language", "contract", "head", "result", "exit").eql?(
      ["W95.2.#{language}", language, "W95.7", head, "executed", 0]
    )

    artifact = File.join(File.dirname(record), "#{language}.json")
    return unless outputs.fetch(artifact) == packet.fetch("artifact_sha256")

    rows = read.call(artifact).fetch("rows")
    return unless rows.eql?(read.call("#{language}/oracle.json"))

    native = read.call("#{language}/native.json")
    library = File.join(language, Gem.win_platform? ? "fee.dll" : "fee.so")
    digest = outputs.fetch(library)
    return unless native.dig("observations", "library_sha256") == digest &&
                  native.dig("fiddle", "observations", "library_sha256") == digest

    # Check the saved binary without loading or executing it.
    PaymentRecheck.read(dir, library, digest)
    contracts(language, rows, native.dig("observations", "calls"), native.dig("fiddle", "observations", "calls"))
  rescue KeyError, TypeError, ArgumentError, SystemCallError, NoMethodError
    nil
  end

  def matrix(reports)
    return unless reports.keys.sort == LANGUAGES.sort

    boundary = (0..3).map do |role|
      { role: role, allowed: false, approved: false, payment_fee: 78, net: 0, native_status: 1 }
    end
    reports.each do |language, comparison|
      expected = { consumer: "W95.2.#{language}", payment_contract: "W95.7", native_contract: "W191.1",
                   shared_fee_matches: 3004, range_errors: 4, at_751: boundary }
      return unless expected.eql?(comparison)
    end
    { criteria: ["95.G101"], inputs: reports.values.sum { |r| r[:shared_fee_matches] + r[:range_errors] },
      comparisons: reports, observers: %w[ctypes fiddle], runtime_equivalence: "unknown", close_allowed: false }
  end

  def ruby_rails_comparison(dir, outputs)
    read = lambda do |path|
      PaymentRecheck.parse(PaymentRecheck.read(dir, path, outputs.fetch(path)))
    end
    rails = read.call("ruby-rails/rails.json")
    return unless rails.fetch("rejections").eql?([422] * 7)
    rows = rails.fetch("decisions")
    oracle = read.call("ruby-rails/oracle.json")
    return unless rows.is_a?(Array) && rows.size == 4 * 752 && rows.eql?(oracle)
    return unless rows.each_with_index.all? do |row, index|
      role, amount = index.divmod(752)
      fee = amount.div(10) + (amount < 375 ? 5 : 3)
      allowed = (role == 1 || role == 2) && amount.between?(1, 750)
      approved = (role == 1 && amount.between?(1, 250)) || (role == 2 && amount.between?(1, 750))
      row == [role, amount, allowed ? 1 : 0, approved ? 1 : 0, fee, approved ? amount + fee : 0]
    end

    native = rails.fetch("native")
    library = "ruby-rails/#{Gem.win_platform? ? 'fee.dll' : 'fee.so'}"
    digest = outputs.fetch(library)
    path = File.realpath(File.join(dir, library)).tr("\\", "/")
    return unless native.fetch("library_path") == path && native.fetch("loaded_module_path") == path &&
                  native.fetch("library_sha256") == digest && native.fetch("loaded_module_sha256") == digest

    expected_calls = rows.map do |row|
      role, amount, _allowed, _approved, fee, _net = row
      amount == 751 ? [role, amount, 1, 0xA5A5A5A5] : [role, amount, 0, fee]
    end
    return unless native.fetch("calls") == expected_calls
    # Bind the separately saved W191.1 ctypes and Ruby Fiddle observations to
    # the same library and every payment input, including the null-pointer case.
    independent = read.call("ruby-rails/native.json")
    expected_native_calls = expected_calls.map { |_role, amount, status, value| [amount, status, value] } + [[nil, 2, nil]]
    ctypes = independent.fetch("observations")
    fiddle = independent.fetch("fiddle").fetch("observations")
    return unless independent.fetch("observer").is_a?(Array) &&
                  independent.fetch("observer").last == "native/call_fee.py" &&
                  ctypes.fetch("library_sha256") == digest && ctypes.fetch("calls") == expected_native_calls &&
                  fiddle.fetch("library_sha256") == digest && fiddle.fetch("calls") == expected_native_calls
    expected_events = rows.map do |row|
      event = [row[0], row[1], "allowed?", "approved?", "quote_fee", "observe"]
      event << "fee" if row[1] == 751
      event << "net"
    end
    return unless rails.fetch("method_events") == expected_events
    return unless rails.dig("database", "changes").zero? && rails.dig("database", "statements").empty?

    negative = read.call("ruby-rails/negative.json")
    wrong_library = negative.fetch("wrong_library")
    wrong_symbol = negative.fetch("wrong_symbol")
    symbol_data_only = negative.fetch("symbol_data_only")
    bypass = negative.fetch("bypass")
    wrong_library_file = "ruby-rails/#{Gem.win_platform? ? 'wrong-fee.dll' : 'wrong-fee.so'}"
    wrong_symbol_file = "ruby-rails/#{Gem.win_platform? ? 'wrong-symbol.dll' : 'wrong-symbol.so'}"
    data_symbol_file = "ruby-rails/#{Gem.win_platform? ? 'data-symbol.dll' : 'data-symbol.so'}"
    return unless wrong_library.fetch("detected").eql?(true) && wrong_library.fetch("observed") == [2, 375, 1, 1, 42, 417] &&
                  wrong_library.fetch("loaded_module_path") == File.realpath(File.join(dir, wrong_library_file)).tr("\\", "/") &&
                  wrong_library.fetch("loaded_module_sha256") == outputs.fetch(wrong_library_file) &&
                  wrong_library.fetch("sha256") == outputs.fetch(wrong_library_file) &&
                  wrong_library.fetch("loaded_module_sha256") != digest
    return unless wrong_symbol.fetch("exit").is_a?(Integer) && !wrong_symbol.fetch("exit").zero? &&
                  wrong_symbol.fetch("stdout_empty").eql?(true) && wrong_symbol.fetch("missing_symbol").eql?(true) &&
                  outputs.fetch(wrong_symbol_file) == wrong_symbol.fetch("sha256")
    return unless symbol_data_only.fetch("exit").is_a?(Integer) && !symbol_data_only.fetch("exit").zero? &&
                  symbol_data_only.fetch("stdout_empty").eql?(true) &&
                  symbol_data_only.fetch("missing_symbol").eql?(true) &&
                  symbol_data_only.fetch("ruby_missing_symbol").eql?(true) &&
                  symbol_data_only.fetch("has_name_bytes").eql?(true) &&
                  outputs.fetch(data_symbol_file) == symbol_data_only.fetch("sha256")
    return unless bypass.fetch("quote_fee_called").eql?(false) && bypass.fetch("native_calls").eql?(1) &&
                  bypass.fetch("decision") == [2, 375, 1, 1, 40, 415] &&
                  bypass.fetch("method_events") == %w[allowed? approved? fee observe net]

    { consumer: "Ruby/Rails", payment_contract: "W95.7", native_contract: "W191.1",
      input_pairs: rows.size, common_fee_matches: rows.count { |row| row[1] <= 750 }, range_errors: rows.count { |row| row[1] == 751 },
      at_751: rows.select { |row| row[1] == 751 }.map { |row| { role: row[0], allowed: row[2] == 1,
                                                               approved: row[3] == 1, payment_fee: row[4], net: row[5],
                                                               native_status: native.fetch("calls").find { |call| call[0] == row[0] && call[1] == 751 }&.at(2) } },
      loaded_library_sha256: digest, loaded_path_verified: true,
      negatives: { wrong_library: true, wrong_symbol: true, symbol_data_only: true, bypass: true } }
  rescue KeyError, TypeError, ArgumentError, SystemCallError, NoMethodError
    nil
  end

  def ruby_rails_g102_details(inputs:, outputs:, complete:, comparison:)
    dependency_path = "ruby-rails/native.json"
    negative_path = "ruby-rails/negative.json"
    comparison_negatives = comparison.is_a?(Hash) ? comparison[:negatives] : nil
    validated_negatives = comparison_negatives.is_a?(Hash) &&
                          comparison_negatives.keys.map(&:to_s).sort == RUBY_RAILS_NEGATIVES &&
                          comparison_negatives.values.all?(true)
    {
      dependency_evidence: [
        { task: "W191.1", source_path: "#{FIXTURE}/native/fee.c",
          source_sha256: inputs["#{FIXTURE}/native/fee.c"],
          observation_path: dependency_path, observation_sha256: outputs[dependency_path] }
      ],
      negative_evidence: { artifact_path: negative_path, artifact_sha256: outputs[negative_path],
                           cases: RUBY_RAILS_NEGATIVES, validated: complete && validated_negatives },
      unmet: complete ? RUBY_RAILS_UNMET : (RUBY_RAILS_UNMET + [RUBY_RAILS_INCOMPLETE]),
      incomplete_reason: complete ? nil : RUBY_RAILS_INCOMPLETE,
      next_task: complete ? "W95.5" : "W95.7"
    }
  end

  def valid_ruby_rails_g102_record?(record)
    return false unless record.fetch(:criteria).sort == %w[95.G101 95.G102].sort
    complete = record.fetch(:result).to_s == "observed"
    return false unless complete || record.fetch(:result).to_s == "incomplete"
    return false unless [true, false].include?(record.fetch(:dirty_at_start)) &&
                        [true, false].include?(record.fetch(:clean_at_end))
    return false if complete && (record.fetch(:dirty_at_start) || !record.fetch(:clean_at_end))
    return false unless record.fetch(:incomplete_reason) == (complete ? nil : RUBY_RAILS_INCOMPLETE)
    inputs = record.fetch(:input_sha256)
    outputs = record.fetch(:output_sha256)
    digest_valid = ->(value) { value.is_a?(String) && value.match?(/\A[0-9a-f]{64}\z/) }
    return false unless inputs.is_a?(Hash) && outputs.is_a?(Hash) &&
                        inputs.values.all? { |value| digest_valid.call(value) } &&
                        outputs.values.all? { |value| digest_valid.call(value) }
    dependencies = record.fetch(:dependency_evidence)
    return false unless dependencies.is_a?(Array) && dependencies.count { |entry| entry.is_a?(Hash) && entry[:task] == "W191.1" } == 1
    dependency = dependencies.find { |entry| entry.fetch(:task) == "W191.1" }
    return false unless dependency && dependency.fetch(:source_path) == "#{FIXTURE}/native/fee.c" &&
                        dependency.fetch(:observation_path) == "ruby-rails/native.json" &&
                        digest_valid.call(dependency.fetch(:source_sha256)) &&
                        dependency.fetch(:source_sha256) == inputs.fetch(dependency.fetch(:source_path))
    observation_sha = dependency.fetch(:observation_sha256)
    if complete
      return false unless digest_valid.call(observation_sha) &&
                          observation_sha == outputs.fetch(dependency.fetch(:observation_path))
    elsif observation_sha.nil?
      return false if outputs.key?(dependency.fetch(:observation_path))
    else
      return false unless digest_valid.call(observation_sha) &&
                          observation_sha == outputs[dependency.fetch(:observation_path)]
    end

    negative = record.fetch(:negative_evidence)
    return false unless negative.fetch(:artifact_path) == "ruby-rails/negative.json" &&
                        negative.fetch(:cases).sort == RUBY_RAILS_NEGATIVES && negative.fetch(:validated) == complete
    negative_sha = negative.fetch(:artifact_sha256)
    if complete
      return false unless digest_valid.call(negative_sha) &&
                          negative_sha == outputs.fetch(negative.fetch(:artifact_path))
    elsif negative_sha.nil?
      return false if outputs.key?(negative.fetch(:artifact_path))
    else
      return false unless digest_valid.call(negative_sha) &&
                          negative_sha == outputs[negative.fetch(:artifact_path)]
    end
    comparison = record.fetch(:comparison)
    if complete
      return false unless comparison.is_a?(Hash) && comparison.fetch(:negatives).keys.map(&:to_s).sort == RUBY_RAILS_NEGATIVES &&
                          comparison.fetch(:negatives).values.all?(true)
    end
    expected_unmet = complete ? RUBY_RAILS_UNMET : (RUBY_RAILS_UNMET + [RUBY_RAILS_INCOMPLETE])
    return false unless record.fetch(:unmet) == expected_unmet
    return false unless record.fetch(:next_task) == (complete ? "W95.5" : "W95.7")
    return false unless record.fetch(:close_allowed) == false

    true
  rescue KeyError, TypeError, NoMethodError, ArgumentError
    false
  end

  def run_all(destination)
    head = git("rev-parse", "HEAD")
    return unless git("status", "--porcelain").empty?

    dir = private_path(destination)
    Dir.mkdir(dir, 0o700)
    reports = {}
    LANGUAGES.each do |language|
      return unless run(language, File.join(dir, language)) do |report|
        return if report[:dirty_at_start] || report[:head] != head
        reports[language] = report[:comparison]
      end
    end
    return unless git("rev-parse", "HEAD") == head && git("status", "--porcelain").empty?

    ruby_rails = nil
    rails_complete = run_ruby_rails(File.join(dir, "ruby-rails")) do |report|
      return if report[:dirty_at_start] || report[:head] != head
      ruby_rails = report[:comparison]
    end
    return unless rails_complete && ruby_rails

    matrix(reports)&.merge(ruby_rails_binding: ruby_rails)
  end

  def run_ruby_rails(destination)
    raise ArgumentError unless destination

    dir = private_path(destination)
    head = git("rev-parse", "HEAD")
    dirty = !git("status", "--porcelain").empty?
    inputs = INPUTS.to_h { |name| [name, Digest::SHA256.file(File.join(ROOT, name)).hexdigest] }
    Dir.mkdir(dir, 0o700)
    argv = [RbConfig.ruby, TEST, "--seed", "95", "--verbose", "-n", "/^test_ruby_rails_native_binding_w95_7_against_w191_1$/"]
    env = { "ML50_BOUNDARY_EVIDENCE" => dir, "MT_NO_PLUGINS" => "1", "MT_CPU" => "1" }
    log, status = Open3.capture2e(RailsFormal::CheckoutGit::ENVIRONMENT.merge(env), *argv, chdir: ROOT, binmode: true)
    File.binwrite(File.join(dir, "test.log"), log)
    files = Dir.glob("**/*", base: dir).select { |name| File.file?(File.join(dir, name)) }
    outputs = files.to_h { |name| [name, Digest::SHA256.file(File.join(dir, name)).hexdigest] }
    clean_at_end = git("status", "--porcelain").empty?
    required = %w[ruby-rails/rails.json ruby-rails/oracle.json ruby-rails/negative.json ruby-rails/native.json]
    required << "ruby-rails/#{Gem.win_platform? ? 'fee.dll' : 'fee.so'}"
    same_inputs = inputs.all? { |name, sha| Digest::SHA256.file(File.join(ROOT, name)).hexdigest == sha }
    same_outputs = workspace_matches?(log, outputs, "ruby-rails")
    complete = !dirty && clean_at_end && same_inputs && same_outputs && status.success? &&
               log.match?(/^1 runs, [1-9]\d* assertions, 0 failures, 0 errors, 0 skips\r?$/) &&
               (required - files).empty? && git("rev-parse", "HEAD") == head
    observed = ruby_rails_comparison(dir, outputs) if complete
    complete &&= !observed.nil?
    report = { task: "W95.7.ruby_rails", criteria: %w[95.G101 95.G102], head: head,
               dirty_at_start: dirty, clean_at_end: clean_at_end,
               comparison: observed, argv: argv, exit: status.exitstatus,
               result: complete ? "observed" : "incomplete", inputs_unchanged: same_inputs,
               workspace_digest_matches: same_outputs, input_sha256: inputs, output_sha256: outputs,
               close_allowed: false, scope: "bounded Ruby/Rails binding; separate from four-language matrix" }
    report.merge!(ruby_rails_g102_details(inputs: inputs, outputs: outputs, complete: complete, comparison: observed) || {})
    record_valid = valid_ruby_rails_g102_record?(report)
    unless record_valid
      complete = false
      report[:result] = "incomplete"
      report.merge!(ruby_rails_g102_details(inputs: inputs, outputs: outputs, complete: false, comparison: observed) || {})
    end
    complete &&= record_valid
    File.open(File.join(dir, "evidence.json"), "wbx") { |file| file.write(JSON.pretty_generate(report)) }
    yield report if complete && block_given?
    complete
  end

  def private_path(destination)
    path = File.expand_path(destination)
    dir = File.join(File.realpath(File.dirname(path)), File.basename(path))
    raise ArgumentError if dir.downcase.start_with?(File.realpath(ROOT).downcase + "/")

    dir
  end

  def run(language, destination)
    raise ArgumentError unless LANGUAGES.include?(language) && destination

    dir = private_path(destination)
    head = git("rev-parse", "HEAD")
    dirty = !git("status", "--porcelain").empty?
    inputs = INPUTS.to_h { |name| [name, Digest::SHA256.file(File.join(ROOT, name)).hexdigest] }
    Dir.mkdir(dir, 0o700)
    filter = "/^(test_#{language}_payment_w95_2_against_w191_1|test_native_mutations_expose_shared_and_payment_only_boundaries)$/"
    argv = [RbConfig.ruby, TEST, "--seed", "95", "--verbose", "-n", filter]
    env = { "ML50_BOUNDARY_EVIDENCE" => dir, "MT_NO_PLUGINS" => "1", "MT_CPU" => "1" }
    log, status = Open3.capture2e(RailsFormal::CheckoutGit::ENVIRONMENT.merge(env), *argv, chdir: ROOT, binmode: true)
    File.binwrite(File.join(dir, "test.log"), log)
    files = Dir.glob("**/*", base: dir).select { |name| File.file?(File.join(dir, name)) }
    outputs = files.to_h { |name| [name, Digest::SHA256.file(File.join(dir, name)).hexdigest] }
    records = files.grep(%r{\A#{language}/[^/]+/run\.json\z})
    expected = ["#{language}/oracle.json", "#{language}/native.json"] +
               [375, 751].flat_map { |n| %w[native.json differences.json].map { |f| "mutant-#{n}/#{f}" } }
    same_inputs = inputs.all? { |name, sha| Digest::SHA256.file(File.join(ROOT, name)).hexdigest == sha }
    workspaces = [language, "mutant-375", "mutant-751"]
    same_outputs = workspaces.all? { |name| workspace_matches?(log, outputs, name) }
    complete = same_inputs && same_outputs && status.success? && log.match?(/^2 runs, [1-9]\d* assertions, 0 failures, 0 errors, 0 skips\r?$/) &&
               records.one? && (expected - files).empty? && git("rev-parse", "HEAD") == head
    observed = comparison(dir, language, records.first, outputs, head) if complete
    complete &&= !observed.nil?
    report = {
      task: "W95.7", criteria: %w[95.G101 95.G102], head: head, dirty_at_start: dirty,
      consumer: "W95.2.#{language}", comparison: observed, packet_records: records, native: "W191.1 C via Python ctypes",
      argv: argv, exit: status.exitstatus, result: complete ? "observed" : "incomplete",
      inputs_unchanged: same_inputs, workspace_digests_match: same_outputs,
      input_sha256: inputs, output_sha256: outputs, close_allowed: false,
      limits: %w[consumer_specific_native_binding_not_checked runtime_equivalence_unknown independent_review_pending],
      next_task: complete ? "W95.5" : "W95.7"
    }
    File.open(File.join(dir, "evidence.json"), "wbx") { |file| file.write(JSON.pretty_generate(report)) }
    yield report if complete && block_given?
    complete
  end
end

if $PROGRAM_NAME == __FILE__
  begin
    raise ArgumentError unless ARGV.size == 2
    if ARGV.first == "--all"
      result = PaymentBoundaryEvidence.run_all(ARGV.last)
      puts JSON.generate(result || { status: "incomplete", close_allowed: false })
      exit(result ? 0 : 1)
    elsif ARGV.first == "ruby-rails"
      exit(PaymentBoundaryEvidence.run_ruby_rails(ARGV.last) ? 0 : 1)
    end
    exit(PaymentBoundaryEvidence.run(*ARGV) ? 0 : 1)
  rescue ArgumentError, SystemCallError, RuntimeError
    warn "Use ruby tools/ml50_payment_boundary_evidence.rb LANGUAGE_OR_ruby-rails_OR_--all NEW_PRIVATE_DIRECTORY outside the checkout"
    exit 2
  end
end

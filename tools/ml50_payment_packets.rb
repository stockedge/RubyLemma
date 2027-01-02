# frozen_string_literal: true

require "digest"
require_relative "../lib/rails_formal/checkout_git"
require "json"
require "open3"
require "tmpdir"
require_relative "ml50_payment_recheck"

# W95.5 local orchestration only. Never consume a previous run as evidence.
root = File.expand_path("..", __dir__)
tasks = {
  "rust" => %w[rust_payment_policy rust_rejects_stale_dependency_lock],
  "python" => %w[python_payment_policy],
  "ruby" => %w[frozen_consumer_rejects_unlocked_dependency_before_running_policy
               clean_temp_consumer_matches_independent_python_oracle_on_the_full_domain
               threshold_mutants_are_detected_by_the_independent_oracle consumer_rejects_non_integer_inputs],
  "kotlin" => %w[kotlin_payment_policy]
}
dependencies = {
  "rust" => %w[rustc cargo Cargo.lock],
  "python" => %w[venv pip flit_core==3.12.0],
  "ruby" => %w[bundler Gemfile.lock lean_ruby],
  "kotlin" => %w[JDK21 gradle adapters/ml50/kotlin/packages.sha256]
}
packets = tasks.to_h do |language, names|
  id = "W95.2.#{language}"
  suite = language == "ruby" ? "test/ml50_ruby_dogfood_consumer_test.rb" : "test/ml50_policy_consumers_test.rb"
  tests = names.map { |name| "test_#{name}" }
  [id, { id: id, language: language, parent: "W95.2", contract: "W95.7",
         dependencies: %w[ruby python3 lake formal/ML50/DogfoodPolicy.lean test/fixtures/ml50/dogfood/ruby/oracle.py] +
                       dependencies.fetch(language),
         command: [RbConfig.ruby, suite, "-n", "/^(#{tests.join('|')})$/", "--seed", "95"],
         tests: tests, artifact_name: "#{language}.json" }]
end
if ARGV == ["--list"]
  puts JSON.pretty_generate(packets)
  exit 0
end

packet = packets[ARGV.first]
unless packet && ARGV.size == 2 && File.directory?(ARGV.last)
  warn "unknown packet or missing output directory: use --list or W95.2.LANGUAGE EXISTING_DIR"
  exit 2
end

head, err, git = Open3.capture3(RailsFormal::CheckoutGit::ENVIRONMENT, "git", "rev-parse", "--verify", "HEAD^{commit}", chdir: root)
abort err unless git.success?
dir = Dir.mktmpdir("#{packet.fetch(:id)}-", File.realpath(ARGV.last))
artifact = File.join(dir, packet.fetch(:artifact_name))
log = File.join(dir, "run.log")
record = File.join(dir, "run.json")
env = { "ML50_POLICY_REPORT_DIR" => dir, "ML50_RUBY_MUTANT_REPORT" => artifact }
output, status = Open3.capture2e(RailsFormal::CheckoutGit::ENVIRONMENT.merge(env), *packet.fetch(:command), chdir: root)
File.binwrite(log, output)
ran = begin
  options, progress = PaymentRecheck.test_receipt(output)
  filter, seed = packet.fetch(:command).values_at(3, 5)
  status.success? && options == "Run options: -n #{filter.inspect} --seed #{seed}" &&
    progress.size == packet.fetch(:tests).size && File.size?(artifact)
rescue PaymentRecheck::Rejection
  false
end
result = packet.merge(head: head.strip, packet_sha256: Digest::SHA256.hexdigest(JSON.generate(packet)),
                      runner_sha256: Digest::SHA256.file(__FILE__).hexdigest,
                      suite_sha256: Digest::SHA256.file(File.join(root, packet[:command][1])).hexdigest,
                      record: record, log: log, log_sha256: Digest::SHA256.file(log).hexdigest,
                      exit: status.exitstatus, result: ran ? "executed" : "failed", close_allowed: false,
                      next_work_id: PaymentRecheck.next_work_id(packet.fetch(:id), ran ? "executed" : "failed"))
if ran
  result.merge!(artifact: artifact, artifact_sha256: Digest::SHA256.file(artifact).hexdigest)
end
File.binwrite(record, JSON.pretty_generate(result))
puts JSON.generate(result)
exit(ran ? 0 : 1)

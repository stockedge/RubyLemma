# frozen_string_literal: true

require "json"
require "open3"
require "rbconfig"

# Run each deliberately weakened validator in a separate Ruby process.
# Neither the implementation on disk nor its manifest pin is rewritten.
root = File.expand_path("..", __dir__)
validator = "lib/rails_formal/proof_composition.rb"
test_file = "test/proof_composition_test.rb"
mutations = {
  "ignore_theorem_links" => ["unless links[\"header_linked\"] && result[\"theorem_links\"].eql?(links)", "if false"],
  "ignore_reported_command" => ['command == result["command"]', "true"],
  "ignore_runtime_summary" => ['runtime.eql?(report["runtime"])', "true"]
}
test_name = "test_r3_negative_dual_reports_are_rejected"
child = <<~'RUBY'
  target, replacement = ARGV.shift(2)
  require "./test/proof_composition_test"
  path = "lib/rails_formal/proof_composition.rb"
  source = File.read(path, encoding: "utf-8")
  method = source[/^    def validate_dual_report!.*?^    end$/m]
  abort "mutation must have exactly one target" unless method && method.scan(target).one?
  RailsFormal.module_eval("module ProofComposition\nmodule_function\n" + method.sub(target, replacement) + "\nend", path)
RUBY

def check_run(argv, root)
  stdout, stderr, status = Open3.capture3(*argv, chdir: root)
  abort "unexpected test error: #{stdout} #{stderr}" unless stdout.match?(/1 runs?, \d+ assertions?, [01] failures?, 0 errors?, 0 skips?/)
  [stdout, status]
end

baseline = [RbConfig.ruby, test_file, "-n", test_name]
stdout, status = check_run(baseline, root)
abort stdout unless status.success?
failures = ["unlinked theorem", "unrelated command", "fabricated count"]
results = mutations.each_with_index.map do |(name, (from, to)), i|
  out, process = check_run([RbConfig.ruby, "-e", child, "--", from, to, "-n", test_name], root)
  abort "#{name} was not killed by its intended assertion: #{out}" unless
    process.exitstatus == 1 && out.include?("#{failures.fetch(i)} should be rejected") && out.match?(/1 failures?/)
  { "mutation" => name, "failed_assertion" => failures.fetch(i), "exit_status" => process.exitstatus }
end
puts JSON.pretty_generate("test" => test_name, "validator" => validator, "ruby" => RUBY_VERSION,
                          "baseline_exit" => status.exitstatus, "killed" => results)

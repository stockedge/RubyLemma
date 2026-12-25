# frozen_string_literal: true

require_relative "../lib/ml50/profile_probe"

probe = ML50::ProfileProbe
profiles = ML50::AdapterSDK::LANGUAGE_PROFILES.values.sort
abort "oracle coverage differs from registered profiles" unless profiles == probe::FILES.keys.sort
rows = profiles.map { |profile| probe.compare(profile) }
matched = rows.all? { |r| r["status"] == "matched" }
commit = IO.popen(%w[git rev-parse HEAD], &:read).strip
abort "missing Git revision" unless commit.match?(/\A[0-9a-f]{40}\z/)
report = {
  "issue" => 90, "criterion" => "#90.C1", "commit" => commit,
  "command" => "ruby tools/ml50_profile_probe.rb", "seed" => nil, "sampling" => "fixed fixtures",
  "status" => matched ? "matched_with_guards" : "incomplete",
  "sha256" => %w[lib/ml50/adapter_sdk.rb lib/ml50/adapters.rb lib/ml50/profile_probe.rb tools/ml50_profile_probe.rb
                 lib/ml50/kotlin_runtime.rb adapters/ml50/kotlin/packages.sha256
             lib/ml50/jvm_runtime.rb adapters/ml50/scala/packages.sha256].to_h do |file|
    [file, Digest::SHA256.file(File.expand_path("../#{file}", __dir__)).hexdigest]
  end,
  "limitations" => [
    "Unsigned local observations. No theorem claim or evidence approval.",
    "C17 and C++20 guard signed overflow and zero division without executing undefined operations.",
    "Ruby and Python have unbounded integers. Their boundary input is INT64_MAX.",
    "Number profiles probe MAX_SAFE_INTEGER. Infinity uses a string in the JSON transport.",
    "SQLite 3 only. No general SQL dialect equivalence.",
    "Null compares the host null representation. Unicode compares literal preservation.",
    "Short circuit compares the observable evaluation count of the right operand.",
    "The typed Lean integer fragment does not cover binary64 or SQLite REAL."
  ],
  "tcb" => ["Ruby model and process runner", "local compilers, runtimes and standard libraries"],
  "profiles" => rows
}
puts JSON.pretty_generate(report)
exit 1 unless matched

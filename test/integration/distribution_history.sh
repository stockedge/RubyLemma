#!/usr/bin/env bash
# OPS4.C2/C3: run inside fresh Linux namespaces, using only local Git objects.
set -euo pipefail
umask 077
root=$(pwd -P)
test "$root" != /
test -f "$root/tools/gap_212_distribution.rb"
old=13b3abdaa4aa9f9a699321e914f93d5a3db50658
new=$(git rev-parse HEAD)
test "$old" != "$new"
work=$(mktemp -d /tmp/rails-history.XXXXXXXX)
echo "Private logs and packages: $work"
mkdir "$work"/{sources,home}
cp "$root/tools/validate_distribution_history_receipt.rb" "$work/validate_distribution_history_receipt.rb"
for revision in "$old" "$new"; do
  mkdir "$work/sources/$revision"
  archive_paths=(
    LICENSE
    docs/rails_formal/INSTALL_EN.md
    docs/rails_formal/INSTALL_JA.md
    lib/rails_formal/gap_212_distribution.rb
    lib/rails_formal/read_only_inventory.rb
    tools/gap_212_distribution.rb
  )
  # checkout_git.rb is a real runtime dependency in revisions that load the
  # read-only inventory. Keep older revisions authentic when it did not exist.
  if git cat-file -e "$revision:lib/rails_formal/checkout_git.rb" 2>/dev/null; then
    archive_paths+=(lib/rails_formal/checkout_git.rb)
  fi
  git archive "$revision" "${archive_paths[@]}" |
    tar -x -C "$work/sources/$revision"
done
git archive "$new" test/fixtures/rails_demo/neutral_rails_consumer |
  tar -x -C "$work"
cd "$work"
unset GIT_DIR GIT_WORK_TREE GIT_INDEX_FILE RUBYOPT BUNDLE_GEMFILE
export HOME="$work/home" GIT_CONFIG_NOSYSTEM=1 GIT_TERMINAL_PROMPT=0
mv test/fixtures/rails_demo/neutral_rails_consumer target
mkdir -p target/db
python3 -c 'import sqlite3; sqlite3.connect("target/db/test.sqlite3").execute("CREATE TABLE marker(id INTEGER)")'
git -C target init -q
git -C target add -f .
git -C target -c user.name=Neutral -c user.email=neutral@example.invalid commit -qm fixture
cp -r "sources/$new" manager
cp -r "sources/$new" sources/broken
# This dependency exists during packaging but must disappear at diagnosis.
touch sources/checkout_only.rb
printf '\nrequire "%s/sources/checkout_only.rb"\n' "$work" >> sources/broken/lib/rails_formal/read_only_inventory.rb
build() {
  ruby -r "./sources/$1/lib/rails_formal/gap_212_distribution" -rjson -e '
    source, version, output = ARGV
    meta = source == "broken" ? {} : { "source_commit" => source }
    puts JSON.pretty_generate(RailsFormal::Gap212Distribution.build_package(
      root: File.expand_path("sources/#{source}"), version: version, output: output, metadata: meta))
  ' "$1" "$2" "$3" > "$3-build.json"
}
build "$old" v1 old
build "$new" v2 new
build broken v1 broken
printf '%s\n' "$old" "$new" > revisions
unshare --user --map-root-user --mount --net --propagation private bash -seu -- "$root" "$work" <<'ISOLATED'
set -o pipefail
mount -t tmpfs tmpfs "$1"
mount -t tmpfs tmpfs sources
test ! -e "$1/tools/gap_212_distribution.rb"
test ! -e sources/checkout_only.rb
mount --bind target target
mount -o remount,bind,ro target
cat /proc/net/dev > interfaces.log
python3 - <<'PY'
import socket
if [name for _, name in socket.if_nameindex()] != ["lo"]:
    raise SystemExit("unexpected network interfaces")
PY
run() {
  local rc=0
  "$@" || rc=$?
  printf '%s' "$rc" >> commands.log
  printf ' %q' "$@" >> commands.log
  printf '\n' >> commands.log
  return "$rc"
}
ruby -rprism -rpsych -e 'puts RUBY_DESCRIPTION, Prism::VERSION, Psych::VERSION' > runtime.log
cli() { run ruby manager/tools/gap_212_distribution.rb "$@"; }
snapshot() {
  git --no-optional-locks -C target rev-parse HEAD
  git --no-optional-locks -C target status --porcelain
  find target -type f -print0 | sort -z | xargs -0 sha256sum
}
snapshot > before
diagnose() {
  run ruby "install/versions/$1/payload/bin/rails_formal_diagnose.rb" --root "$PWD/target" > "$2.json"
  cp install/state.json "$2-state.json"
  snapshot > "$2-files"
  cmp before "$2-files"
}
cli install --package old --install-root install --offline > install.json
diagnose 1.0.0 first
cli upgrade --package new --install-root install --offline > upgrade.json
diagnose 2.0.0 second
cli rollback --install-root install --version v1 > rollback.json
diagnose 1.0.0 restored
cli install --package broken --install-root negative --offline > negative-install.json
if run ruby negative/versions/1.0.0/payload/bin/rails_formal_diagnose.rb --root "$PWD/target" > negative.out 2> negative.err; then
  echo "checkout-dependent package unexpectedly ran" >&2
  exit 1
fi
grep -q 'checkout_only.rb' negative.err
grep -q 'LoadError' negative.err
snapshot > negative-files
cmp before negative-files
ruby -rjson -rdigest - <<'RUBY'
versions = %w[1.0.0 2.0.0 1.0.0]
old, current = File.readlines("revisions", chomp: true)
rows = %w[first second restored].each_with_index.map do |step, i|
  report = JSON.parse(File.read("#{step}.json"))
  version = versions.fetch(i)
  state = JSON.parse(File.read("#{step}-state.json"))
  abort step unless state.fetch("current_version") == version && report.fetch("package_version") == version
  manifest = File.binread("install/versions/#{version}/manifest.json")
  abort step unless JSON.parse(manifest).dig("package", "source_commit") == [old, current, old].fetch(i)
  abort step unless report.fetch("package_manifest_sha256") == Digest::SHA256.hexdigest(manifest)
  abort step unless report.fetch("status") == "passed" && report.dig("target", "file_count").positive?
  abort step unless %w[unchanged git_state_unchanged database_unchanged].all? { |k| report.dig("target", k) == true }
  abort step unless report.dig("target", "git_state_before", "git_repository") == true
  abort step unless report.dig("target", "database_files_before").any? { |row| row["path"] == "db/test.sqlite3" }
  abort step unless report.dig("network", "guard_installed") && report.dig("network", "connections_attempted") == 0
  report.fetch("diagnosis").fetch_values("input_manifest_sha256", "verdict_digest")
end
abort "diagnoses differ" unless rows.uniq.one? && rows.first.all? { |s| /\A[0-9a-f]{64}\z/.match?(s) }
puts "Three consistent diagnoses. Checkout-dependent package rejected."
RUBY
sha256sum *.json *.log *.tar revisions before *-files negative.err negative.out > SHA256SUMS
ruby -rjson -rdigest - <<'RUBY'
old, current = File.readlines("revisions", chomp: true)
versions = %w[1.0.0 2.0.0 1.0.0]
sources = [old, current, old]
names = %w[first second restored]
diagnoses = names.each_with_index.map do |name, index|
  report_path = "#{name}.json"
  state_path = "#{name}-state.json"
  files_path = "#{name}-files"
  report = JSON.parse(File.read(report_path))
  state = JSON.parse(File.read(state_path))
  version = versions.fetch(index)
  abort "invalid #{name} diagnosis" unless state.fetch("current_version") == version && report.fetch("package_version") == version
  manifest = File.binread("install/versions/#{version}/manifest.json")
  abort "invalid #{name} source revision" unless JSON.parse(manifest).dig("package", "source_commit") == sources.fetch(index)
  abort "invalid #{name} package digest" unless report.fetch("package_manifest_sha256") == Digest::SHA256.hexdigest(manifest)
  abort "invalid #{name} diagnosis status" unless report.fetch("status") == "passed" && report.dig("target", "file_count").positive?
  abort "target changed during #{name}" unless %w[unchanged git_state_unchanged database_unchanged].all? { |key| report.dig("target", key) == true }
  abort "Git state missing for #{name}" unless report.dig("target", "git_state_before", "git_repository") == true
  abort "database missing for #{name}" unless report.dig("target", "database_files_before").any? { |row| row["path"] == "db/test.sqlite3" }
  abort "offline guard missing for #{name}" unless report.dig("network", "guard_installed") && report.dig("network", "connections_attempted") == 0
  { "name" => name, "version" => version, "source_revision" => sources.fetch(index), "report" => report_path,
    "state" => state_path, "target_snapshot" => files_path }
end
abort "target changed by expected rejection" unless File.binread("before") == File.binread("negative-files")
abort "expected package rejection missing" unless File.read("negative.err").include?("checkout_only.rb") && File.read("negative.err").include?("LoadError")
abort "unexpected network interfaces" unless File.read("interfaces.log").lines.drop(2).filter_map { |line| line.split.first }.sort == ["lo:"]
abort "offline CLI invocation missing" unless File.read("commands.log").include?("--offline")

artifact_names = %w[install.json upgrade.json rollback.json first.json first-state.json first-files second.json second-state.json second-files restored.json restored-state.json restored-files before negative-files negative.err negative.out interfaces.log commands.log runtime.log revisions install/versions/1.0.0/manifest.json install/versions/2.0.0/manifest.json]
artifacts = artifact_names.to_h do |name|
  abort "missing artifact #{name}" unless File.file?(name)
  [name, Digest::SHA256.file(name).hexdigest]
end
attempted_connections = diagnoses.sum do |row|
  JSON.parse(File.read(row.fetch("report"))).dig("network", "connections_attempted")
end
abort "network attempt counter missing or nonzero" unless attempted_connections == 0
receipt = {
  "schema" => "rails-formal.distribution-history-receipt/v1",
  "issues" => [84, 212],
  "work_ids" => ["OPS4.C2", "OPS4.C3"],
  "revisions" => { "old" => old, "new" => current },
  "operations" => { "install" => "install.json", "upgrade" => "upgrade.json", "rollback" => "rollback.json" },
  "diagnoses" => diagnoses,
  "target" => { "unchanged" => true, "git_unchanged" => true, "database_unchanged" => true,
    "before_snapshot" => "before" },
  "offline" => { "isolated_network_namespace" => true, "interfaces_artifact" => "interfaces.log",
    "command_log" => "commands.log", "guard_reported_connection_attempts" => attempted_connections },
  "expected_rejection" => { "package" => "broken", "stderr_artifact" => "negative.err",
    "required_markers" => ["checkout_only.rb", "LoadError"], "target_snapshot" => "negative-files" },
  "policy" => { "approval" => false, "close_allowed" => false, "arbitrary_command_execution" => false },
  "artifacts" => artifacts
}
File.write("receipt.json", JSON.pretty_generate(receipt) + "\n")
RUBY
ruby "$2/validate_distribution_history_receipt.rb" "$PWD/receipt.json"
ISOLATED

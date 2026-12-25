# frozen_string_literal: true

# Index local replay records. A file association never grants a criterion pass.
require "digest"
require "json"

root = File.expand_path("../audit", __dir__)
read = ->(file) { JSON.parse(File.read(File.join(root, file), encoding: "UTF-8")) }
snapshot = read.call("github-issues-2026-12-13.json")
closed = snapshot.fetch("issues").select { |issue| issue.fetch("state") == "CLOSED" }
criteria = read.call("closed-integrity-116.json").fetch("issues").to_h { |row| [row.fetch("number"), row] }
abort "closed issue set changed" unless closed.map { _1.fetch("number") }.sort == criteria.keys.sort

records = Hash.new { |hash, key| hash[key] = [] }
files = Dir.glob(["closed-*.json", "native-replay-*.json"], base: root).sort - ["closed-integrity-116.json"]
files.each do |file|
  data = read.call(file)
  ids = data["issues"] || [data["issue"]].compact
  ids = data.fetch("runs").map { _1.fetch("issue") }.uniq if ids.empty?
  ids.each do |entry|
    id = entry.is_a?(Hash) ? entry.fetch("number") : entry
    abort "unrecognized replay issue #{id} in #{file}" unless criteria.key?(id)
    records[id] << file
  end
end

lines = ["# Closed issue replay index", "",
         "This index associates the #{closed.size} closed issues in the [snapshot](github-issues-2026-12-13.json) with local replay records.",
         "All #{criteria.values.sum { _1.fetch('criteria').size }} criteria still require individual review for closure. Results apply to the revisions and environments in each record.",
         "Regenerate with `ruby scripts/index_closed_replays.rb`. Use `--check` to detect drift.", "",
         "| Issue | Criteria pending review | Local evidence |", "|---|---|---|"]
closed.sort_by { _1.fetch("number") }.each do |issue|
  id = issue.fetch("number")
  row = criteria.fetch(id)
  ids = row.fetch("criteria")
  abort "stale issue #{id}" unless issue.fetch("revision") == row.fetch("revision") &&
    issue.fetch("body").scan(/^- \[[ xX]\]/).length == ids.uniq.size && ids.uniq == ids
  abort "no replay for ##{id}" if records[id].empty?
  links = records[id].map { |file| "[#{file}](#{file})" }.join("<br>")
  lines << "| [##{id}](#{issue.fetch('url')}) | #{ids.join(', ')} | #{links} |"
end

lines.concat(["", "## Record digests", "", "SHA-256 uses LF line endings.", ""])
files.each do |file|
  digest = Digest::SHA256.hexdigest(File.binread(File.join(root, file)).gsub("\r\n", "\n"))
  lines << "- `#{digest}`  #{file}"
end
path = File.join(root, "CLOSED_REPLAYS.md")
text = lines.join("\n") + "\n"
case ARGV
when [] then File.write(path, text)
when ["--check"]
  abort "stale replay index" unless File.read(path, encoding: "UTF-8").gsub("\r\n", "\n") == text
else abort "usage: ruby scripts/index_closed_replays.rb [--check]"
end

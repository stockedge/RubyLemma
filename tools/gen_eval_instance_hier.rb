# frozen_string_literal: true

require "fileutils"
require "digest"
require_relative "../lib/rails_formal/gen_eval_instance_hier"

unless ARGV.size == 2
  warn "usage: ruby tools/gen_eval_instance_hier.rb FILE NEW_OUTPUT_DIR"
  exit 2
end

root = File.expand_path(ARGV[0])
out = File.expand_path(ARGV[1])
unless File.exist?(root)
  warn "input path does not exist: #{root}"
  exit 2
end

files = if File.directory?(root)
          Dir.glob("{app,lib,spec,test}/**/*.rb", base: root).sort
        else
          directory, file = File.split(root)
          root = directory
          [file]
        end

begin
  FileUtils.mkdir_p(out)
rescue SystemCallError => error
  warn error.message
  exit 2
end

rows = files.each_with_index.flat_map do |file, index|
  begin
    source = File.binread(File.join(root, file))
    dir = File.join(out, index.to_s)
    FileUtils.mkdir_p(dir)
    items = RailsFormal::GenEvalInstanceHier.audit(source, file, dir)
    Dir.rmdir(dir) if Dir.empty?(dir)
    items.map do |item|
      item["file"] = "#{index}/#{item["file"]}" if item["file"]
      item["certificate"] = "#{index}/#{item["certificate"]}" if item["certificate"]
      item.merge("path" => file, "source_sha256" => Digest::SHA256.hexdigest(source))
    end
  rescue SystemCallError, ArgumentError, EncodingError, SystemStackError => error
    [{"path" => file, "status" => "unknown", "reason" => error.class.name,
      "whole_program" => "unknown", "unexecuted_branch_reachability" => "unknown",
      "arbitrary_eval_soundness" => "unknown"}]
  end
end

report = {
  "files_scanned" => files.size,
  "whole_program" => "unknown",
  "unexecuted_branch_reachability" => "unknown",
  "arbitrary_eval_soundness" => "unknown",
  "sites" => rows
}
File.binwrite(File.join(out, "report.json"), JSON.pretty_generate(report))
puts JSON.generate("files" => files.size, "results" => rows.size,
                   "proved" => rows.count { |row| row["status"] == "proved" })
exit(!rows.empty? && rows.all? { |row| row["status"] == "proved" } ? 0 : 1)

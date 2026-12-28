# frozen_string_literal: true
require "fileutils"
require "digest"
require_relative "../lib/rails_formal/gen_eval_nested_exception"

unless ARGV.size == 2
  warn "usage: ruby tools/gen_eval_nested_exception.rb FILE NEW_OUTPUT_DIR"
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

rows = files.each_with_index.flat_map do |file, i|
  begin
    source = File.binread(File.join(root, file))
    dir = File.join(out, i.to_s)
    FileUtils.mkdir_p(dir)
    items = RailsFormal::GenEvalNestedException.audit(source, file, dir)
    Dir.rmdir(dir) if Dir.empty?(dir)
    items.map do |item|
      item["file"] = "#{i}/#{item["file"]}" if item["file"]
      item["certificate"] = "#{i}/#{item["certificate"]}" if item["certificate"]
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
                   "proved" => rows.count { |r| r["status"] == "proved" })
exit(!rows.empty? && rows.all? { |r| r["status"] == "proved" } ? 0 : 1)

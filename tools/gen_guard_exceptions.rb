# frozen_string_literal: true
require_relative "../lib/rails_formal/gen_guard_exception"

abort "usage: ruby tools/gen_guard_exceptions.rb FILE_OR_RAILS_ROOT NEW_OUTPUT_DIR" unless ARGV.size == 2
root,out = ARGV.map { |p| File.expand_path(p) }
files = if File.directory?(root)
          Dir.glob("{app,lib,spec,test}/**/*.rb",base:root).sort
        else
          root,file = File.split(root)
          [file]
        end
Dir.mkdir(out)
rows = files.each_with_index.flat_map do |file,i|
  begin
    source = File.binread(File.join(root,file))
    dir = File.join(out,i.to_s)
    Dir.mkdir(dir)
    items = RailsFormal::GenGuardException.audit(source,file,dir)
    Dir.rmdir(dir) if Dir.empty?(dir)
    items.map do |item|
      item["file"] = "#{i}/#{item["file"]}" if item["file"]
      item.merge("path"=>file,"source_sha256"=>Digest::SHA256.hexdigest(source))
    end
  rescue SystemCallError, ArgumentError, EncodingError, SystemStackError => error
    [{"path"=>file,"status"=>"unknown","reason"=>error.class.name}]
  end
end
report = {"files_scanned"=>files.size,"sites"=>rows,"whole_program"=>"unknown"}
File.binwrite(File.join(out,"report.json"),JSON.pretty_generate(report))
puts JSON.generate("files"=>files.size,"results"=>rows.size,"proved"=>rows.count { |r| r["status"] == "proved" })
exit(!rows.empty? && rows.all? { |r| r["status"] == "proved" } ? 0 : 1)

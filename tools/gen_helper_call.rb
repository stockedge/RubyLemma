# frozen_string_literal: true
require_relative "../lib/rails_formal/gen_helper_call"
require "json"
require "pathname"

abort "usage: ruby tools/gen_helper_call.rb SOURCE.rb OUTPUT.lean [APP_ROOT AUDIT.json]" unless
  [2,4].include?(ARGV.size) && ARGV[1].end_with?(".lean")
file,output,root,report = ARGV
source = File.binread(file)
begin
  options = {}
  if report
    path = Pathname(file).realpath.relative_path_from(Pathname(root).realpath).to_s.tr("\\","/")
    raise ArgumentError,"source outside app" if path.start_with?("../")
    data = JSON.parse(File.binread(report))
    raise ArgumentError,"invalid audit" unless Hash === data
    options = {audit:data,path:path}
  end
  doc = RailsFormal::GenHelperCall.new.generate(source,**options)
  raise ArgumentError,"no supported helper calls" if doc[:edges].empty? && doc[:blocks].empty?
rescue ArgumentError, JSON::ParserError, SyntaxError => error
  warn JSON.generate(status:"unknown",reason:error.message)
  exit 1
end
File.open(output,"wx") { |f| f.write(doc[:lean]) }
puts JSON.generate(status:"generated",dispatch:"unknown",**doc.slice(:edges,:blocks,:observations))

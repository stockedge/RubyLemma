# frozen_string_literal: true
require_relative "../lib/rails_formal/gen_spec_suite"

infer = ARGV.first == "--infer"
ARGV.shift if infer
preserve = infer && ARGV.first == "--preserve-arguments"
ARGV.shift if preserve
abort "Usage: ruby tools/gen_spec_suite.rb [--infer [--preserve-arguments]] APP_ROOT NEW_OUTPUT_DIR [SEED]" unless (2..3).cover?(ARGV.size)
root,dir,seed = ARGV
abort "Missing app directory" unless File.directory?(root)
seed = Integer(seed || "42",10,exception:false)
abort "Expected a nonnegative integer seed" unless seed && seed >= 0
abort "Output path already exists" if File.exist?(dir)
Dir.mkdir(dir)
report = if infer
           require_relative "../lib/rails_formal/gen_suite_law"
           RailsFormal::GenSuiteLaw.check(root,dir,seed:seed)
         else
           RailsFormal::GenSpecSuite.check(root,dir,seed:seed)
         end
if preserve && report["status"] == "proved"
  require_relative "../lib/rails_formal/gen_conditional_arguments"
  proofs = report["suite"]["files"].each_with_index.map do |file,i|
    source = File.binread(File.join(root,file.fetch("relative_path")))
    unless Digest::SHA256.hexdigest(source) == file.fetch("sha256_source")
      next {"status"=>"unknown","reason"=>"source_changed"}
    end
    folder = "argument_model_#{i}"
    Dir.mkdir(File.join(dir,folder))
    proof = RailsFormal::GenConditionalArguments.check(source,File.join(dir,folder))
    proof["file"] = File.join(folder,proof["file"]) if proof["file"]
    proof.merge("relative_path"=>file["relative_path"])
  rescue SystemCallError
    {"status"=>"unknown","reason"=>"argument_model_unavailable"}
  end
  report["argument_preservation"] = proofs
  report["status"] = "unknown" if proofs.empty? || proofs.any? { |p| p["status"] != "proved" }
  report["status"] = "blocked" if proofs.any? { |p| p["status"] == "blocked" }
end
json = JSON.pretty_generate(report)
File.binwrite(File.join(dir,"report.json"),json)
puts json
exit({"proved"=>0,"unknown"=>1,"blocked"=>2}.fetch(report["status"],1))

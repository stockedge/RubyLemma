# frozen_string_literal: true
require_relative "gen_site_arguments"
require_relative "gen_argument_code"
require_relative "gen_nested_matcher_app"

module RailsFormal
  module GenSuiteLaw
    module_function

    def artifact(dir,row)
      text = File.binread(File.join(dir,row.fetch("file")))
      throw :unsupported unless Digest::SHA256.hexdigest(text) == row.fetch("sha256")
      text
    end

    def claim(i,inputs,expected)
      value,*args = inputs
      tail = args.map { |n| "(#{n})" }.join(" ")
      expr = "nestedModel x " + args.each_index.map { |j| "arg#{j}" }.join(" ")
      args.each_index.reverse_each do |j|
        expr = "SuiteInput.matcherArg#{i}_#{j}.bind (fun arg#{j} => #{expr})"
      end
      rewrites = ["SuiteInput.controlCompilation#{i}.2.2"] +
        args.each_index.map { |j| "SuiteInput.replay_matcherArg#{i}_#{j}" }
      <<~LEAN
        theorem suiteExpectation#{i} :
            ((SuiteInput.controlSource#{i}.map Prod.fst).bind
              (fun x => #{expr})) = some #{expected} := by
          rw [#{rewrites.join(", ")}]
          change nestedModel (#{value}) #{tail} = some #{expected}
          rw [inferredUniversal]
          decide
      LEAN
    end

    def collect(root,file,rows,replayed)
      source = File.binread(File.join(root,file.fetch("relative_path")))
      throw :unsupported unless Digest::SHA256.hexdigest(source) == file.fetch("sha256_source")
      scanner = GenSpecInput.new
      scanner.visit(Prism.parse(source).value)
      throw :unsupported unless scanner.examples.size == file.fetch("inputs").size
      frames = scanner.frames(RubyVM::InstructionSequence.compile(source))
      scanner.examples.each_with_index.map do |block,i|
        outer = block.body.body.last
        matcher = outer.arguments.arguments.first
        throw :unsupported unless Prism::CallNode === matcher && !matcher.receiver && !matcher.block
        ids = rows.each_index.select { |j| rows[j]["name"] == matcher.name.to_s }
        throw :unsupported unless ids.one?
        id = ids.first
        inputs = replayed.fetch("vectors").fetch(i)
        line,name,positive,observed = file.fetch("calls").fetch(i)
        throw :unsupported unless replayed.fetch("matcher_ids")[i] == id &&
          line == outer.message_loc.start_line && name == matcher.name.to_s &&
          positive == (outer.name == :to) && observed == inputs
        key = file.fetch("sites").fetch(i).fetch("location")
        throw :unsupported unless frames[key].one?
        ops = GenArgumentCode.program(block,frames[key].first)
        replay = GenArgumentCode.theorem(i,ops,block.locals.size,inputs.drop(1))
        [id,i,inputs,positive,replay]
      end
    end

    def check(root,dir,seed:42,&proposal)
      report = {"scope"=>"suite_integer_implications","whole_program"=>"unknown",
                "status"=>"unknown","implications"=>[]}
      suite = GenSiteArguments.check(root,dir,seed:seed)
      report["suite"] = suite
      return report.merge("status"=>suite["status"]) unless suite["status"] == "proved"
      app = GenNestedMatcherApp.check(root,dir,runtime:true,infer_models:true,&proposal)
      report["generalization"] = app
      return report.merge("status"=>app["status"]) unless app["status"] == "proved"
      rows = app.fetch("matchers")
      catch(:unsupported) do
        require_relative "gen_suite_arguments"
        arguments = report["arguments"] = []
        groups = suite["files"].each_with_index.map do |file,f|
          replayed = catch(:blocked) { GenSuiteArguments.replay(root,dir,file,f,rows) }
          return report.merge("status"=>"blocked") unless replayed
          arguments << replayed
          return report.merge("status"=>replayed["status"]) unless replayed["status"] == "proved"
          collect(root,file,rows,replayed).group_by(&:first)
        end
        rows.each_with_index do |row,id|
          observed = row.fetch("samples",[]).map(&:first)
          required = groups.flat_map { |group| group.fetch(id,[]).map { |e| e[2] } }
          throw :unsupported unless observed.tally == required.tally
        end
        groups.each_with_index do |by_matcher,f|
          input = artifact(dir,arguments[f])
          by_matcher.each do |id,entries|
            row = rows.fetch(id)
            throw :unsupported unless row.dig("law","status") == "proved" &&
              row.dig("observation_check","status") == "proved"
            law = artifact(dir,row.fetch("law"))
            throw :unsupported unless law.start_with?(artifact(dir,row))
            claims = entries.map { |_,i,args,expected| claim(i,args,expected) }.join("\n")
            bytecode = entries.map(&:last).join("\n")
            text = law + "\nnamespace SuiteInput\n" + input + "\n" + bytecode + "\nend SuiteInput\n" + claims
            proof = GenAudit.verify(dir,"suite_law_#{f}_#{id}.lean",text)
            report["implications"] << proof.merge("file_id"=>f,"matcher_id"=>id,
                                                   "examples"=>entries.map { |e| e[1] })
          end
        end
        proofs = report["implications"]
        report["status"] = "blocked" if proofs.any? { |p| p["status"] == "blocked" }
        report["status"] = "proved" if !proofs.empty? && proofs.all? { |p| p["status"] == "proved" }
        return report
      end
      report.merge("reason"=>"unmatched_suite_evidence")
    rescue SystemCallError, KeyError, EncodingError
      report.merge("status"=>"unknown","reason"=>"missing_suite_evidence")
    end
  end
end

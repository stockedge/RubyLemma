# frozen_string_literal: true
require_relative "gen_suite_law"

module RailsFormal
  module GenSuiteArguments
    module_function

    def evaluate(text, names)
      calls = names.map do |name|
        unless name.match?(/\A[A-Za-z_][A-Za-z0-9_']*\z/)
          throw :unsupported
        end
        name
      end

      query = <<~LEAN
        #eval ([#{calls.join(", ")}] : List (Option Int)).zipIdx.forM fun (v,i) => do
          match v with
          | some n => IO.println s!"MODEL {i} {n}"
          | none => IO.println s!"MODEL {i} none"
      LEAN

      out, _, status, timeout = Gen05.run_lean(text + "\n" + query)
      throw :blocked unless status

      answers = out.scan(/^MODEL (\d+) (-?\d+|none)\r?$/)
      unless status.success? && !timeout &&
             answers.map(&:first) == names.each_index.map(&:to_s)
        throw :unsupported
      end

      answers.map { |_, value| value == "none" ? throw(:unsupported) : Integer(value, 10) }
    end

    def replay(root,dir,file,id,rows)
      text = GenSuiteLaw.artifact(dir,file)
      source = File.binread(File.join(root,file.fetch("relative_path")))
      throw :unsupported unless Digest::SHA256.hexdigest(source) == file.fetch("sha256_source")
      scanner = GenSpecInput.new
      scanner.visit(Prism.parse(source).value)
      throw :unsupported unless scanner.examples.size == file.fetch("inputs").size
      definitions = {}
      ids = []
      groups = scanner.examples.each_with_index.map do |block,i|
        matcher = block.body.body.last.arguments.arguments.first
        throw :unsupported unless Prism::CallNode === matcher && !matcher.receiver && !matcher.block
        matches = rows.each_index.select { |j| rows[j]["name"] == matcher.name.to_s }
        throw :unsupported unless matches.one?
        ids << matches.first
        args = matcher.arguments&.arguments || []
        throw :unsupported unless args.size == rows[ids.last].fetch("captures").size
        env = block.locals.each_with_index.to_h { |name,j| [name,"(pair.2[#{j}]?).join"] }
        args.each_with_index.map do |node,j|
          name = "matcherArg#{i}_#{j}"
          expr = GenBranchInput.expr(node,env)
          definitions[name] = "def #{name} : Option Int := do let pair ← controlSource#{i}; #{expr}"
          name
        end
      end
      program = text + "\n" + definitions.values.join("\n").b + "\n"
      names = definitions.keys
      values = names.empty? ? {} : names.zip(evaluate(program,names)).to_h
      claims = names.map do |name|
        "set_option maxRecDepth 4096 in\ntheorem replay_#{name} : #{name} = some (#{values.fetch(name)}) := by decide"
      end
      vectors = groups.each_with_index.map { |g,i| [file["inputs"][i], *values.values_at(*g)] }
      proof = GenAudit.verify(dir,"suite_arguments_#{id}.lean",program+claims.join("\n"))
      proof.merge("vectors"=>vectors,"matcher_ids"=>ids,"relative_path"=>file["relative_path"])
    end

    def check(root,dir,seed:42,&proposal)
      report = {"status"=>"unknown","scope"=>"observed_matcher_arguments","whole_program"=>"unknown","files"=>[]}
      suite = GenSpecSuite.check(root,dir,seed:seed)
      return report.merge("status"=>suite["status"]) unless suite["status"] == "proved"
      app = GenNestedMatcherApp.check(root,dir,runtime:true,infer_models:true,&proposal)
      return report.merge("status"=>app["status"]) unless app["status"] == "proved"
      rows = app.fetch("matchers")
      catch(:blocked) do
        catch(:unsupported) do
          required = Hash.new { |h,k| h[k] = [] }
          suite.fetch("files").each_with_index do |file,id|
            proof = replay(root,dir,file,id,rows)
            report["files"] << proof
            return report.merge("status"=>proof["status"]) unless proof["status"] == "proved"
            proof["matcher_ids"].zip(proof["vectors"]) { |j,v| required[j] << v }
          end
          rows.each_with_index do |row,j|
            throw :unsupported unless required[j].tally == row.fetch("samples",[]).map(&:first).tally
          end
          return report.merge("status"=>"proved") unless report["files"].empty?
        end
        return report.merge("reason"=>"unmatched_argument_evidence")
      end
      report.merge("status"=>"blocked")
    rescue SystemCallError, KeyError, EncodingError
      report.merge("reason"=>"unavailable_argument_evidence")
    end
  end
end

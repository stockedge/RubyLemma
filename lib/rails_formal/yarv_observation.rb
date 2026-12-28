# frozen_string_literal: true
require_relative "yarv_coverage"
require_relative "gen_runtime"
require_relative "yarv_db_history"

module RailsFormal
  # Explicit opt-in: executes the project's trusted RSpec suite, including hooks.
  module YarvObservation
    module_function

    def analyze(root:,dir:,mapping:nil)
      YarvDbHistory.validate(mapping) unless mapping.nil?
      root = File.realpath(root)
      before = YarvSpecProject.new(root,diagnostic:true)
      doc,code = GenRuntime.execute(root,"spec",observe_eq:true,db_snapshots:mapping)
      after = YarvSpecProject.new(root,diagnostic:true)
      raise ArgumentError,"spec snapshot changed during execution" unless before.digest == after.digest
      bind(root,before,doc,code,dir,mapping)
    rescue ArgumentError, KeyError, TypeError, JSON::ParserError, SystemCallError => e
      {"status"=>"unknown","reason"=>e.message}
    end

    def bind(root,project,doc,code,dir,mapping=nil)
      sites = project.nodes.flat_map do |file,nodes|
        YarvCoverage.inventory(nodes).map do |row|
          row.merge("file"=>file,"file_sha256"=>project.manifest.fetch("sha256").fetch(file))
        end
      end
      index = sites.group_by { |s| [File.realpath(File.join(root,s["file"])),s["verb_line"]] }
      examples = doc.fetch("examples")
      issues = []
      issues << "RSpec did not pass" unless code == 0 && !examples.empty? && examples.values.all?("passed")
      observed = []
      seen = {}
      doc.fetch("events").each_with_index do |event,i|
        path = File.expand_path(event.fetch("path"),root)
        candidates = index.fetch([path,event["line"]],[])
        site = candidates.first
        if candidates.one? && site.key?("expected") && event["matcher"] == "eq" &&
            event["verb"] == site["polarity"] && event["expected"].eql?(site["expected"]) &&
            examples[event["example"]] == "passed"
          observed << site.merge("example"=>event["example"],"event"=>i,"actual"=>event.fetch("actual"))
          observed.last["worker"] = event.fetch("worker") if mapping
          seen[site] = true
        else
          issues << {"event"=>i,"reason"=>candidates.size > 1 ? "ambiguous call site" : "unbound or failed assertion"}
        end
      end
      missing = sites.reject { |s| seen.key?(s) }
      issues << "no bound observations" if observed.empty?
      issues << "unobserved expectation sites" unless missing.empty?
      result = {"status"=>"unknown","scope"=>"finite_rspec_eq_observations",
                "project_proof"=>"unknown","source_sha256"=>project.digest,"rspec_exit"=>code,
                "examples"=>examples,"events"=>observed,"unobserved"=>missing,"issues"=>issues,
                "static_boundaries"=>project.issues}
      return result unless issues.empty?
      text = proof(observed)
      if mapping
        result.merge!("scope"=>"finite_rspec_db_observations","mapping"=>mapping,"traces"=>doc.fetch("traces"))
        result["intervals"] = doc.fetch("intervals",{})
        text << YarvDbHistory.proof(observed,doc,mapping)
      end
      cert = GenAudit.verify(dir,"observations.lean",text)
      result["certificate"] = cert
      result["status"] = cert["status"] == "proved" ? "observed" : cert["status"]
      result
    end

    def literal(v)
      case v
      when Integer then ".int (#{v})"
      when TrueClass, FalseClass then ".bool #{v}"
      else raise ArgumentError,"unsupported runtime value"
      end
    end

    def proof(rows)
      data = rows.map do |row|
        "(#{literal(row.fetch('actual'))}, #{literal(row.fetch('expected'))}, #{row['polarity'] == 'to'})"
      end
      <<~LEAN
        -- Bound event records SHA-256: #{Digest::SHA256.hexdigest(JSON.generate(rows))}
        inductive ObservationValue where
          | int (v : Int)
          | bool (v : Bool)
          deriving DecidableEq
        def observations : List (ObservationValue × ObservationValue × Bool) :=
          [#{data.join(",\n   ")}]
        theorem observedComparisons :
            observations.length = #{rows.size} ∧ observations.length > 0 ∧
            observations.all (fun (a,b,p) => decide (a = b) == p) = true := by decide
      LEAN
    end
  end
end

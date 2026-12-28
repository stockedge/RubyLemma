# frozen_string_literal: true
require_relative "yarv_spec_bridge"
require_relative "rspec_expectation_extractor"

module RailsFormal
  module YarvCoverage
    module_function

    # Inventory syntax even when a Rails bootstrap or unsupported DSL prevents proof.
    def inventory(nodes,spans:false)
      stack = nodes.map { |node| [node,nil] }
      rows = []
      until stack.empty?
        node,parent = stack.pop
        if Prism::CallNode === node && node.name == :expect && !node.receiver
          assertion = Prism::CallNode === parent && parent.receiver.equal?(node) &&
            %i[to to_not not_to].include?(parent.name)
          matcher = assertion && parent.arguments&.arguments&.first
          name = Prism::CallNode === matcher && !matcher.receiver ? matcher.name.to_s : nil
          row = {"line"=>node.location.start_line,"column"=>node.location.start_column,
                   "matcher"=>name,"polarity"=>(assertion ? parent.name.to_s : nil)}
          if assertion
            if spans
              row["start_offset"] = parent.location.start_offset
              row["end_offset"] = parent.location.end_offset
            end
            target = node.arguments&.arguments&.first
            if Prism::CallNode === target && !target.receiver && !target.arguments && !target.block
              row["accessor"] = target.name.to_s
            end
            row["verb_line"] = parent.message_loc.start_line
            row["site_sha256"] = Digest::SHA256.hexdigest(parent.slice)
            if name == "eq" && !node.block && node.arguments&.arguments&.one? &&
                !parent.safe_navigation? && !parent.block && parent.arguments.arguments.one? &&
                !matcher.block && matcher.arguments&.arguments&.one?
              literal = matcher.arguments.arguments.first
              case literal
              when Prism::IntegerNode then row["expected"] = literal.value
              when Prism::TrueNode then row["expected"] = true
              when Prism::FalseNode then row["expected"] = false
              end
            end
          end
          rows << row
        end
        node.compact_child_nodes.each { |child| stack << [child,node] }
      end
      rows.sort_by { |row| [row["line"],row["column"]] }
    end

    # Use the exact Prism snapshot that produced the proof, without reopening
    # a potentially changed file or booting the application.
    def compare_sites(project,file,calls,proofs)
      invalid = project.issues.any? { |issue| issue["file"] == file && issue["reason"] == "invalid Ruby" }
      visitor = RSpecExpectationExtractor::StaticSpecVisitor.new(file,project.manifest["sha256"].fetch(file),nil,{})
      project.nodes.fetch(file).each { |node| node.accept(visitor) } unless invalid
      static = visitor.examples.flat_map do |example|
        example.fetch("expects").map do |item|
          location = item.fetch("source_location")
          [location.values_at("start_offset","end_offset"),item,example["static_skipped"]]
        end
      end.group_by(&:first)
      verified = proofs.group_by { |row| row.values_at("start_offset","end_offset","source_sha256") }
      calls.each do |call|
        span = call.values_at("start_offset","end_offset")
        matches = static.delete(span) || []
        call["extraction_status"] = invalid ? "invalid_source" : "not_extracted"
        if matches.one?
          _,item,skipped = matches.first
          call["extraction_status"] = item.fetch("extraction_status")
          call["static_skipped"] = skipped
          call["unsupported_reason"] = item["unsupported_reason"] if item["unsupported_reason"]
        elsif !matches.empty?
          call["extraction_status"] = "ambiguous"
        end
        evidence = verified[span + [call["site_sha256"]]]
        call["proof_scope"] = "unknown"
        next if invalid || call["static_skipped"] || matches.size > 1 || !evidence&.one?
        call.merge!(evidence.first.slice("proof_scope","proof_file","theorem"))
      end
      static.values.flatten(1).map do |span,item,skipped|
        {"file"=>file,"start_offset"=>span.first,"end_offset"=>span.last,
         "extraction_status"=>item.fetch("extraction_status"),"static_skipped"=>skipped,"proof_scope"=>"unknown"}
      end
    end

    def analyze(root:,dir:)
      project = YarvSpecProject.new(root,diagnostic:true)
      joint = YarvSpecBridge.analyze(source:project,dir:dir)
      entries = project.manifest.fetch("entries")
      reports = entries.each_with_index.map do |file,i|
        subset = project.isolate(file)
        report = {"file"=>file,"dependencies"=>subset.nodes.keys - [file],
                  "issues"=>subset.issues,"status"=>"unknown"}
        if joint["status"] == "proved"
          report["status"] = "proved"
          report["scope"] = "joint"
        elsif subset.issues.empty?
          folder = "entry_#{i}"
          Dir.mkdir(File.join(dir,folder))
          result = YarvSpecBridge.analyze(source:subset,dir:File.join(dir,folder))
          report.merge!("scope"=>"isolated","status"=>result["status"],"directory"=>folder,
                        "result"=>result)
        end
        report
      end
      # A successful isolated entry says nothing about another entry or its
      # helpers. Dependencies receive proof credit only in a joint certificate.
      proofs = if joint["status"] == "proved"
        joint.fetch("expectations").each_with_index.map do |row,i|
          row.merge("proof_scope"=>"joint","proof_file"=>"spec_yarv.lean","theorem"=>"case#{i}")
        end
      else
        reports.flat_map do |report|
          next [] unless report["status"] == "proved"
          report.fetch("result").fetch("expectations").each_with_index.filter_map do |row,i|
            next unless row["file"] == report["file"]
            row.merge("proof_scope"=>"isolated","proof_file"=>"#{report.fetch('directory')}/spec_yarv.lean","theorem"=>"case#{i}")
          end
        end
      end.group_by { |row| row.fetch("file") }
      calls = project.nodes.transform_values { |nodes| inventory(nodes,spans:true) }
      unmatched = calls.flat_map { |file,rows| compare_sites(project,file,rows,proofs.fetch(file,[])) }
      sites = calls.values.flatten + unmatched
      {"scope"=>"static_spec_coverage","status"=>joint["status"],"joint"=>joint,
       "project"=>project.manifest,"source_sha256"=>project.digest,"entries"=>reports,
       "expect_calls"=>calls,"extractor_only"=>unmatched,"issues"=>project.issues,
       "summary"=>{"entry_count"=>entries.size,"expect_call_count"=>calls.values.sum(&:size),
                   "proved_entries"=>reports.count { |r| r["status"] == "proved" },
                   "site_count"=>sites.size,"proof_scopes"=>sites.map { |r| r["proof_scope"] }.tally,
                   "extraction_statuses"=>sites.map { |r| r["extraction_status"] }.tally}}
    end
  end
end

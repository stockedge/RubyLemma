# frozen_string_literal: true
require_relative "gen_nested_matcher"

module RailsFormal
  module GenNestedMatcherApp
    class Definitions < Prism::Visitor
      attr_reader :nodes, :dynamic

      def initialize
        @nodes = []
      end

      def visit_call_node(node)
        @dynamic = true if GenSourceAudit::EVAL.include?(node.name) && (node.arguments || !node.block)
        if node.name == :define && %w[RSpec::Matchers ::RSpec::Matchers].include?(node.receiver&.slice)
          nodes << node
        end
        super
      end
    end

    # Keep the exact strings discovered by the existing bounded flow analysis.
    class CandidateScan < GenSourceAudit
      def scan(source, path, depth = 0, compiled: nil)
        (@texts ||= {})[units.size] = source if depth.positive?
        super
      end

      # Tag only standalone mutations. Their return values may differ from
      # the new receiver state, so never use this transfer inside expressions.
      FieldUpdate = Struct.new(:call)
      private_constant :FieldUpdate
      def flow_statement(node,paths)
        return super unless Prism::CallNode === node && %i[merge! update store delete replace].include?(node.name) &&
          !node.block && !node.safe_navigation? && Prism::LocalVariableReadNode === node.receiver &&
          node.receiver.depth.zero?
        @paths = paths
        visit(node)
        assign_paths(paths,node.receiver.name,FieldUpdate.new(node))
      end
      private :flow_statement

      # Keep field maps out of scalar interpolation and positional formatting.
      def values_in(node,env)
        return super unless FieldUpdate === node || field_expression?(node)
        previous = @candidates
        begin
          @candidates = env
          FieldUpdate === node ? updated_fields(node.call) : named_fields(node)
        ensure
          @candidates = previous
        end
      end

      def updated_fields(call)
        rows = stored_fields(call.receiver)
        return unless rows
        args = call.arguments&.arguments || []
        case call.name
        when :merge!, :update
          named_fields(call.copy(name: :merge))
        when :replace
          named_fields(args.first) if args.one?
        when :delete
          return unless args.one? && Prism::SymbolNode === args.first
          rows.map { |row| row.except(args.first.unescaped).freeze }.uniq
        when :store
          return unless args.size == 2 && Prism::SymbolNode === args.first
          key = args.first.unescaped
          values = candidate_tuples([args.last])
          return unless values && rows.size * values.size <= MAX_VALUES
          rows.product(values).map do |row,tuple|
            return if row.size >= MAX_LOCALS && !row.key?(key)
            row.merge(key=>tuple.first).freeze
          end.uniq
        end
      end
      private :updated_fields

      def candidate_values(node)
        return if stored_fields(node)
        super
      end

      def stored_fields(node)
        return unless Prism::LocalVariableReadNode === node && node.depth.zero?
        rows = @candidates && @candidates[node.name]
        rows if rows&.all?(Hash)
      end

      def field_expression?(node)
        Prism::HashNode === node || Prism::KeywordHashNode === node ||
          (Prism::CallNode === node && node.name == :merge)
      end

      def named_fields(node,depth = 0)
        return if depth > MAX_LOCALS
        return stored_fields(node) unless field_expression?(node)
        if Prism::CallNode === node
          return unless node.receiver && !node.block && !node.safe_navigation?
          parts = [node.receiver,*(node.arguments&.arguments || [])]
        else
          parts = node.elements
        end
        return if parts.size > MAX_LOCALS
        rows = [{}]
        parts.each do |part|
          alternatives = case part
          when Prism::AssocNode
            return unless Prism::SymbolNode === part.key
            key = part.key.unescaped
            candidate_tuples([part.value])&.map { |tuple| {key=>tuple.first} }
          when Prism::AssocSplatNode
            named_fields(part.value,depth+1)
          else
            named_fields(part,depth+1)
          end
          return unless alternatives && rows.size * alternatives.size <= MAX_VALUES
          rows = rows.product(alternatives).map do |left,right|
            merged = left.merge(right)
            return if merged.size > MAX_LOCALS
            merged.freeze
          end.uniq
        end
        rows
      end
      private :values_in, :candidate_values, :stored_fields, :field_expression?, :named_fields

      # Discover named formats without executing application methods. Preserve
      # repeated references by resolving each key once per candidate tuple.
      def builder_values(node)
        args = node.arguments&.arguments || []
        template,hash = case node.name
        when :% then [node.receiver,args.first] if args.one?
        when :format,:sprintf then args if !node.receiver && args.size == 2
        end
        rows = stored_fields(hash)
        return super unless rows || field_expression?(hash)
        return if node.block || node.safe_navigation?
        templates = candidate_values(template)
        rows ||= named_fields(hash)
        return unless templates&.all?(String) && rows && templates.size * rows.size <= MAX_VALUES
        templates.product(rows).map do |text,values|
          positional = []
          pattern = text.gsub(/%%|%\{(\w+)\}|%<(\w+)>([sd])|%/) do |token|
            next token if token == "%%"
            key = Regexp.last_match(1) || Regexp.last_match(2)
            return unless values.key?(key)
            positional << values.fetch(key)
            "%" + (Regexp.last_match(3) || "s")
          end
          bounded_format(pattern,positional) || (return)
        end.uniq
      rescue Encoding::CompatibilityError, ArgumentError
        nil
      end
      private :builder_values

      def each_candidate(errors)
        units.each do |parent|
          parent.fetch("dynamic").each do |call|
            site = call.slice("line","column","kind").merge("path"=>parent.fetch("path"),
              "sha256_parent"=>parent.fetch("sha256"))
            ids = call.key?("unit") ? [call["unit"]] : call.fetch("candidates", [])
            if call["truncated"] || ids.empty?
              errors << site.merge("reason"=>call["truncated"] ? "truncated_eval" : "unresolved_eval")
            end
            ids.each do |id|
              child = units.fetch(id)
              unless child["status"] == "compiled"
                errors << site.merge("reason"=>"invalid_candidate","sha256_candidate"=>child["sha256"])
                next
              end
              yield child, @texts.fetch(id), site
            end
          end
        end
        if units.first["status"] != "compiled"
          errors << {"path"=>units.first["path"],"reason"=>"incomplete_scan"}
        end
      end
    end

    module_function

    def prove_nodes(visitor, source, rel, dir, rows, site = nil, certificates = nil, infer_models = false)
      compiled = RubyVM::InstructionSequence.compile(source,rel,rel,1).to_a
      parents = Hash.new { |h,k| h[k] = [] }
      GenSourceAudit.sequences(compiled) do |seq|
        seq[13].grep(Array).each do |ins|
          next unless ins.first == :send && ins[1][:mid] == :define && Array === ins[2]
          parents[ins[2][4][:code_location]] << seq
        end
      end
      sha = Digest::SHA256.hexdigest(source)
      visitor.nodes.each do |node|
        arg = node.arguments&.arguments&.first
        row = {"path"=>rel,"line"=>node.location.start_line,"column"=>node.location.start_column,
               "sha256_source"=>sha,"name"=>(arg.unescaped if Prism::SymbolNode === arg),
               "status"=>"unknown","dispatch"=>"unknown"}
        row.merge!("eval_site"=>site, "execution"=>"unknown") if site
        rows << row
        loc = node.block&.location
        candidates = loc && parents[[loc.start_line,loc.start_column,loc.end_line,loc.end_column]]
        unless candidates&.one?
          row["reason"] = "missing_or_ambiguous_block"
          next
        end
        text = GenNestedMatcher.block_certificate(node,candidates.first,invariant_steps: :polynomial)
        if site || certificates
          row["execution"] = "unknown"
          certificates[rows.size-1] = text if certificates
          outer = GenNestedMatcher.block_sequence(candidates.first,node)
          call = GenMatcherDsl.bodies(node.block).first.first
          body = GenNestedMatcher.block_sequence(outer,call)
          row.merge!(GenMatcherTranslation.identity(body))
          if infer_models
            require_relative "gen_model_samples"
            row["model_input_hints"] = GenModelSamples.input_hints(body,outer[10].size)
          end
          row["captures"] = outer[10].map(&:to_s)
        end
        row.merge!(GenAudit.verify(dir,"nested_matcher_#{rows.size}.lean",text))
      rescue ArgumentError, KeyError, IndexError, SystemStackError
        row["reason"] = "unsupported_shape"
      end
    end

    def check(root, dir, runtime: false, infer: false, infer_models: false, expectations: false, &proposal)
      raise ArgumentError if infer && (!runtime || infer_models)
      if expectations
        raise ArgumentError unless infer || infer_models
        require_relative "gen_source_expectations"
        scanner = GenSourceExpectations.new
      end
      root = File.realpath(root)
      certificates = {} if runtime || infer_models
      rows = []
      errors = []
      Dir.glob("**/*.rb", base: root).sort.each do |rel|
        next if rel.match?(%r{\A(?:vendor|tmp|node_modules|log|coverage)/})
        path = File.join(root,rel)
        next unless File.file?(path) && File.realpath(path).start_with?(root + "/")
        source = File.binread(path)
        parsed = Prism.parse(source)
        raise SyntaxError unless parsed.success?
        visitor = Definitions.new
        visitor.visit(parsed.value)
        scanner&.scan(parsed.value,rel,source)
        prove_nodes(visitor, source, rel, dir, rows, nil, certificates, infer_models) unless visitor.nodes.empty?
        if visitor.dynamic
          scan = CandidateScan.new
          scan.scan(source,rel)
          scan.each_candidate(errors) do |child, text, site|
            nested = Definitions.new
            tree = Prism.parse(text).value
            nested.visit(tree)
            scanner&.scan(tree,child.fetch("path"),text)
            prove_nodes(nested,text,child.fetch("path"),dir,rows,site,certificates,infer_models) unless nested.nodes.empty?
          end
        end
      rescue SyntaxError, SystemCallError, EncodingError, ArgumentError, SystemStackError => e
        errors << {"path"=>rel,"reason"=>e.class.name}
      end
      statuses = rows.map { |r| r["status"] }
      status = if statuses.include?("blocked")
                 "blocked"
               elsif errors.empty? && !rows.empty? && statuses.all?("proved")
                 "proved"
               else
                 "unknown"
               end
      report = {"scope"=>"discovered_nested_match_bodies","status"=>status,"whole_program"=>"unknown",
       "matchers"=>rows,"errors"=>errors}
      if runtime
        require_relative "gen_nested_runtime"
        report["runtime"] = GenNestedRuntime.observe(root,rows,certificates,dir)
        checks = rows.filter_map { |row| row.dig("observation_check","status") }
        if checks.include?("blocked")
          report["status"] = "blocked"
        elsif status != "blocked" && (report["runtime"]["exit_code"] != 0 || checks.include?("unknown"))
          report["status"] = "unknown"
        end
      end
      if infer_models
        require_relative "gen_model_samples"
        result = GenModelSamples.cover(rows,certificates,dir,&proposal)
        report["generalization"] = {"scope"=>"discovered_nested_matchers","status"=>result,
          "observed"=>rows.count { |r| r.key?("law") },
          "model_only"=>rows.count { |r| r.key?("model_law") }}
        report["status"] = result unless result == "proved" || report["status"] == "blocked"
      elsif infer
        require_relative "gen_nested_law"
        result = GenNestedLaw.infer(rows,certificates,dir)
        report["generalization"] = {"scope"=>"observed_nested_matchers","status"=>result}
        report["status"] = result unless result == "proved" || report["status"] == "blocked"
      end
      if scanner
        evidence = scanner.check(rows,certificates,dir)
        report["source_expectations"] = evidence
        report["status"] = evidence["status"] unless evidence["status"] == "proved" || report["status"] == "blocked"
      end
      report
    end
  end
end

# frozen_string_literal: true
require_relative "yarv_locks"
require_relative "yarv_index_sites"

module RailsFormal
  # Only the expression grammar below produces a coverage theorem. The
  # existing flow analysis can suggest other strings without certifying them.
  class YarvEvalCandidates < Prism::Visitor
    include GenStringCandidates
    MAX_SOURCE = 4096
    MAX_TERMS = 64
    MAX_TOTAL = 65_536
    Model = Struct.new(:lean,:values,:paths)
    attr_reader :found

    def initialize
      super
      @found = {}
    end

    def visit_call_node(node)
      if GenSourceAudit::EVAL.include?(node.name) && !node.block && (arg = node.arguments&.arguments&.first)
        @remaining = MAX_TERMS
        model = catch(:unsupported) { expression(arg) }
        values = model ? model.values : eval_candidates(arg)&.first
        values = [] unless values && values.all? { |v| String === v && v.bytesize <= MAX_SOURCE }
        @found[node.message_loc.start_offset] = [node,model,values]
      end
      super
    end

    def self.bytes(text)
      "[#{text.bytes.join(',')}]"
    end

    def literal_model(text)
      throw :unsupported if text.bytesize > MAX_SOURCE
      Model.new("(.literal #{self.class.bytes(text)})",[text.b],[{}])
    end

    def combine(a,b,guard = nil)
      size = guard ? a.values.size + b.values.size : a.values.size * b.values.size
      throw :unsupported if size > MAX_VALUES
      if guard
        paths = a.paths.map { |p| p.merge(guard=>true) } + b.paths.map { |p| p.merge(guard=>false) }
        Model.new("(.branch #{guard} #{a.lean} #{b.lean})",a.values + b.values,paths)
      else
        values = a.values.product(b.values).map do |x,y|
          throw :unsupported if x.bytesize + y.bytesize > MAX_SOURCE
          x + y
        end
        Model.new("(.concat #{a.lean} #{b.lean})",values,a.paths.product(b.paths).map { |x,y| x.merge(y) })
      end
    end

    def expression(node,interpolation = false)
      throw :unsupported if (@remaining -= 1).negative?
      case node
      when Prism::StringNode then literal_model(node.unescaped)
      when Prism::IntegerNode
        throw :unsupported unless interpolation
        literal_model(node.value.to_s)
      when Prism::ParenthesesNode then expression(node.body,interpolation)
      when Prism::StatementsNode
        throw :unsupported unless node.body.one?
        expression(node.body.first,interpolation)
      when Prism::EmbeddedStatementsNode then expression(node.statements,true)
      when Prism::InterpolatedStringNode
        node.parts.reduce(literal_model("")) { |acc,part| combine(acc,expression(part)) }
      when Prism::IfNode, Prism::UnlessNode
        other = Prism::IfNode === node ? node.subsequent : node.else_clause
        other = other.statements if Prism::ElseNode === other
        yes = expression(node.statements,interpolation)
        no = expression(other,interpolation)
        yes,no = no,yes if Prism::UnlessNode === node
        combine(yes,no,node.predicate.location.start_offset)
      when Prism::CaseNode
        throw :unsupported unless node.else_clause && node.conditions.size < MAX_VALUES
        tail = expression(node.else_clause.statements,interpolation)
        node.conditions.reverse_each do |arm|
          throw :unsupported unless Prism::WhenNode === arm
          tail = combine(expression(arm.statements,interpolation),tail,arm.location.start_offset)
        end
        tail
      when Prism::CallNode
        args = node.arguments&.arguments
        throw :unsupported unless node.name == :+ && !node.block && args&.one?
        combine(expression(node.receiver),expression(args.first))
      else throw :unsupported
      end
    end

    def self.proof(index,model)
      values = model.values.map { |text| bytes(text) }
      <<~LEAN
        def source#{index} : Expr := #{model.lean}
        def alternatives#{index} : List Bytes := [#{values.join(',')}]
        theorem exactEnumeration#{index} : enumerate source#{index} = alternatives#{index} := by rfl
        theorem coversSite#{index} (env : Nat → Bool) :
            render env source#{index} ∈ alternatives#{index} := by
          rw [← exactEnumeration#{index}]
          exact covers env _
      LEAN
    end

    def self.analyze(root:,dir:,files:nil,generated:{},origins:[])
      files ||= YarvLocks.sources(root)
      result = {"status"=>"unknown","scope"=>"finite_eval_string_model","project_proof"=>"unknown","sites"=>[]}
      seen = origins.group_by { |r| r.values_at("parent","offset") }
      lean = GenAudit.base("EvalCandidates") + "\nopen EvalCandidates\n"
      budget = MAX_TOTAL
      modeled = []
      pending = files.map { |path,digest| [path,digest,generated[path]] }
      queued = {}
      until pending.empty?
        path,digest,text = pending.shift
        text ||= File.binread(File.join(root,path)).force_encoding(Encoding::UTF_8)
        raise ArgumentError,"changed candidate source" unless Digest::SHA256.hexdigest(text) == digest
        next unless text.b.include?("eval")
        tree = Prism.parse(text)
        raise ArgumentError,"cannot parse candidate source" unless tree.success?
        visitor = new
        visitor.visit(tree.value)
        visitor.found.each do |offset,(node,model,values)|
          observed = seen.fetch([path,offset],[]).map { |r| r["source_sha256"] }.uniq
          row = {"path"=>path,"offset"=>offset,"line"=>node.message_loc.start_line,"kind"=>node.name.to_s,
                 "file_sha256"=>digest,"model_status"=>"unknown","candidates"=>[]}
          result["sites"] << row
          if (budget -= values.sum(&:bytesize) + 1).negative? || modeled.size >= MAX_TERMS
            row["reason"] = "candidate_limit"
            next
          end
          values.map(&:b).uniq.each do |value|
            sha = Digest::SHA256.hexdigest(value)
            candidate = {"sha256"=>sha,"bytes"=>value.bytesize,
              "observation"=>(observed.include?(sha) ? "compiled" : "unobserved"),
              "execution_proof"=>"unknown"}
            row["candidates"] << candidate
            next unless value.include?("eval") && !observed.include?(sha)
            candidate["nested_source"] = "candidate:#{sha}"
            next if queued[sha]
            queued[sha] = true
            pending << [candidate["nested_source"],sha,value.dup.force_encoding(Encoding::UTF_8)]
          end
          unless model
            row["reason"] = values.empty? ? "unsupported_expression" : "discovery_only"
            next
          end
          unless (observed - row["candidates"].map { |v| v["sha256"] }).empty?
            row["reason"] = "observed_outside_model"
            next
          end
          row["theorem"] = "coversSite#{modeled.size}"
          lean << proof(modeled.size,model)
          yield row,node,model,text if block_given?
          modeled << row
        end
      end
      return result if modeled.empty?
      cert = GenAudit.verify(dir,"eval_candidates.lean",lean)
      result["certificate"] = cert
      modeled.each { |row| row["model_status"] = cert["status"] }
      result["status"] = cert["status"] if modeled.size == result["sites"].size || cert["status"] == "blocked"
      result
    rescue ArgumentError, SystemCallError, EncodingError, SystemStackError => e
      result.merge("reason"=>e.message)
    end
  end
end

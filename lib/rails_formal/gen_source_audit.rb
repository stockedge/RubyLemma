# frozen_string_literal: true
require "prism"
require_relative "gen_trim_examples"
require_relative "gen_guard_source"
require_relative "gen_substitution_paths"
require_relative "gen_trim_merge"
require_relative "gen_locals"
require_relative "gen_thread_source"
require_relative "gen_transaction_source"
require_relative "gen_loop"
require_relative "gen_text"
require_relative "gen_array"
require_relative "gen_hash"
require_relative "gen_matcher_translation"
require_relative "gen_bytecode"
require_relative "gen_joint"
require_relative "gen_branch"
require_relative "gen_string_candidates"

module RailsFormal
  # Translation validation compares separately obtained Prism and YARV trees.
  class GenSourceAudit < Prism::Visitor
    include GenLocals
    include GenLoop
    include GenStringCandidates
    include GenMatcherTranslation
    attr_reader :units, :opcodes, :proofs, :direct_inputs
    EVAL = %i[eval class_eval instance_eval module_eval].freeze
    attr_reader :guard_sources, :eval_scopes, :binding_origins, :eval_handler_sources
    attr_reader :substitution_paths, :trim_paths, :trim_bytecode, :trim_prefix, :trim_branch, :trim_flow, :trim_merge
    def initialize
      @trim_index = GenTrimExamples::Index.new
      @direct_inputs = {}
      @guard_sources = {}
      @substitution_paths = {}
      @trim_paths = {}
      @trim_bytecode = {}
      @trim_prefix = {}
      @trim_branch = {}
      @trim_flow = {}
      @trim_merge = {}
      @eval_scopes = {}
      @eval_handler_sources = {}
      @binding_origins = {}
      @eval_texts = {}
      @candidate_bytes = {}
      @units, @opcodes, @proofs = [], Hash.new(0), []
    end

    def self.sequences(value, &block)
      return unless Array === value
      if value.first == "YARVInstructionSequence/SimpleDataFormat"
        yield value
        sequences(value[12], &block)
        sequences(value[13], &block)
      else
        value.each { |child| sequences(child, &block) }
      end
    end

    # Only deserialize the bytes just emitted by this interpreter. This is a
    # structural preservation check, not a proof of Ruby operational semantics.
    def roundtrip(compiled)
      binary = compiled.to_binary
      copy = RubyVM::InstructionSequence.load_from_binary(binary)
      {"status"=>copy.to_a == compiled.to_a ? "identical" : "different",
       "sha256"=>Digest::SHA256.hexdigest(binary)}
    rescue StandardError, NotImplementedError
      {"status"=>"unknown"}
    end

    def trim_snapshot
      @trim_index.snapshot
    end

    def trim_examples
      @trim_index.resolved
    end

    def scan(source, path, depth = 0, compiled: nil)
      previous = [@unit, @depth, @methods]
      @remaining_candidates = 64 if depth.zero?
      @depth, @methods = depth, {}
      @unit = {"path"=>path, "sha256"=>Digest::SHA256.hexdigest(source), "methods"=>[], "dynamic"=>[]}
      @unit["origin"] = depth.zero? ? (compiled ? "runtime" : "file") : "candidate"
      units << @unit
      parsed = Prism.parse(source)
      unless parsed.success?
        @unit["status"] = "syntax_error"
        return
      end
      begin
        # File.binread preserves the hash bytes. Use the parser-selected source
        # encoding for string constants, as the file loader does.
        input = source.dup.force_encoding(parsed.value.location.slice.encoding)
        compiled ||= RubyVM::InstructionSequence.compile(input, path, path, 1)
        @unit["binary_roundtrip"] = roundtrip(compiled)
        offset = compiled.first_lineno - 1
        self.class.sequences(compiled.to_a) do |seq|
          seq[13].grep(Array).each { |row| opcodes[row.first.to_s] += 1 }
          if seq[9] == :block
            a,b,c,d = seq[4].fetch(:code_location)
            @methods[[a-offset,b,c-offset,d,:block]] = seq
          elsif seq[9] == :method
            a,b,c,d = seq[4].fetch(:code_location)
            @methods[[a-offset,b,c-offset,d]] = seq
          end
        end
        @unit["status"] = "compiled"
      rescue SyntaxError, ArgumentError, EncodingError
        @unit["status"] = "compile_error"
      end
      @trim_index.add(parsed.value, path, @unit["sha256"]) if @unit["origin"] == "file"
      visit(parsed.value)
    rescue StandardError, SystemStackError => e
      @unit["status"] = "unknown"
      @unit["error"] = e.class.name
    ensure
      @unit, @depth, @methods = previous
    end

    def record_threads(node,body)
      model = GenThreadSource.new.extract(body,example: Prism::CallNode === node)
      parser = GenTransactionSource.new if !model && Prism::CallNode === node
      model = parser.extract(body) if parser
      return unless model
      entry = {"line"=>node.location.start_line,
        "column"=>node.location.start_column,"model"=>model,"model_correspondence"=>"unknown"}
      entry["transaction_expressions"] = parser.expressions if parser && parser.expressions
      entry["transaction_deltas"] = parser.deltas if entry["transaction_expressions"]
      (@unit["thread_models"] ||= []) << entry
    end

    def visit_call_node(node)
      if %i[it specify example].include?(node.name) && Prism::BlockNode === node.block && !node.block.parameters
        record_threads(node,node.block.body)
      end
      record_matcher(node)
      if EVAL.include?(node.name) && (node.arguments || !node.block)
        arg = node.arguments&.arguments&.first
        row = {"line"=>(node.message_loc || node.location).start_line, "column"=>node.location.start_column, "kind"=>node.name.to_s, "status"=>"unknown"}
        row["node_id"] = node.node_id if node.respond_to?(:node_id)
        @unit["dynamic"] << row
        if Prism::StringNode === arg && @depth < 8
          row["unit"] = units.length
          row["status"] = "literal_source_only"
          @eval_texts[units.length] = arg.unescaped if @depth.zero? && arg.unescaped.bytesize <= MAX_BYTES
          scan(arg.unescaped, "#{@unit['path']}@#{row['line']}:#{node.location.start_column}", @depth + 1)
        elsif @depth < 8 && (found = eval_candidates(arg)) && found.first.all?(String)
          values,guards = found
          if @trim_trace.any?(&:last)
            trim_rows[row.object_id] = @trim_trace.dup
            trim_links[row.object_id] = @trim_edges.dup.freeze
          end
          substitution_rows[row.object_id] = @substitution_trace unless @substitution_trace.empty?
          row["candidates"] = []
          values.each do |text|
            if @remaining_candidates.zero?
              row["truncated"] = true
              break
            end
            @remaining_candidates -= 1
            @candidate_bytes[units.size] = text.b.freeze
            @eval_texts[units.size] = text if @depth.zero?
            row["candidates"] << units.size
            scan(text, "#{@unit['path']}@#{row['line']}:candidate#{units.size}", @depth + 1)
          end
          row["candidate_guards"] = guards.take(row["candidates"].size) if guards.flatten.any? { |g| !g.empty? }
        end
      end
      super
    end

    def visit_def_node(node)
      record_threads(node,node.body) unless node.parameters
      loc = node.location
      entry = {"name"=>node.name.to_s,"line"=>loc.start_line,"status"=>"unknown"}
      @unit["methods"] << entry
      seq = @methods[[loc.start_line,loc.start_column,loc.end_line,loc.end_column]]
      if seq && @unit["origin"] == "file" && (matcher = @matcher_helpers&.delete(node))
        entry.merge!(GenMatcherTranslation.identity(seq))
        entry["matcher_name"] = matcher
      end
      pair = translation(node, seq) if seq
      if pair
        entry["scope"] = "literal_hash_key" if pair.first.first == "hash"
        entry["scope"] = "optional_integer_array" if pair.first.first == "array"
        entry["scope"] = GenText.scope(pair.first) if pair.first.first == "text"
        entry["arity"] = node.parameters.requireds.length
        entry["proof_index"] = proofs.size
        entry["status"] = "pending"
        record_direct(pair.first,seq,0,node.body.body.first) if node.body.body.one?
        proofs << [entry, *pair]
      end
      super
      register_eval_scope(node.body,seq,[],method_node:node) if seq && @unit["origin"] == "file"
      return unless Prism::StatementsNode === node.body && node.parameters &&
        node.parameters.requireds.all?(Prism::RequiredParameterNode)
      node.body.body.each do |call|
        next unless Prism::CallNode === call && EVAL.include?(call.name) && call.respond_to?(:node_id)
        site = @unit["dynamic"].find { |r| r["node_id"] == call.node_id && r["candidate_guards"] }
        @guard_sources[site.object_id] = GenGuardSource.new(node,call,@candidate_bytes,seq) if site
        @substitution_paths[site.object_id] = GenSubstitutionPaths.new(node,call,@candidate_bytes,seq) if site && substitution_rows.key?(site.object_id)
        @trim_paths[site.object_id] = GenTrimPaths.new(node,call,@candidate_bytes,seq) if site && trim_rows.key?(site.object_id)
        @trim_bytecode[site.object_id] = GenTrimExecution.new(node,call,@candidate_bytes,seq) if site && trim_rows.key?(site.object_id)
        @trim_prefix[site.object_id] = GenTrimPrefix.new(node,call,@candidate_bytes,seq) if site && trim_rows.key?(site.object_id)
        @trim_branch[site.object_id] = GenTrimBranch.new(node,call,@candidate_bytes,seq) if site && trim_rows.key?(site.object_id)
        @trim_flow[site.object_id] = GenTrimFlow.new(node,call,@candidate_bytes,seq) if site && trim_rows.key?(site.object_id)
        @trim_merge[site.object_id] = GenTrimMerge.new(node,call,@candidate_bytes,seq) if site && trim_rows.key?(site.object_id)
      end
    end

    # Frame zero is reserved for the eval program itself. Keep each lexical
    # table separately, even if a block shadows a name from its parent.
    def register_eval_scope(body,seq,parents,method_node:nil)
      return unless seq && body && parents.size < 16 && seq[10].all?(Symbol)
      tables = [seq[10]] + parents
      return if tables.sum(&:size) > 64
      visit = lambda do |node|
        case node
        when Prism::BlockNode
          register_eval_scope(node.body,matcher_sequence(node),tables)
        when Prism::LambdaNode
          next unless node.respond_to?(:node_id)
          child = @methods.values.find { |b| b[9] == :block && b[4][:node_id] == node.node_id }
          register_eval_scope(node.body,child,tables)
        when Prism::DefNode,Prism::ClassNode,Prism::ModuleNode,Prism::SingletonClassNode
          next
        else
          node.compact_child_nodes.each { |child| visit.call(child) }
          next unless Prism::CallNode === node && !node.block && node.respond_to?(:node_id)
          if node.name == :binding && !node.receiver && !node.arguments
            key = [@unit["path"],@unit["sha256"],node.location.start_line,node.node_id]
            @binding_origins[key] = [tables,seq]
          end
          next unless node.name == :eval
          args = node.arguments&.arguments
          next unless args && [1,2].include?(args.size)
          next if node.receiver && !(args.one? && Prism::LocalVariableReadNode === node.receiver && !node.safe_navigation?)
          env = node.receiver || args[1]
          saved = Prism::LocalVariableReadNode === env
          next if env && !saved && !(Prism::CallNode === env && env.name == :binding && !env.receiver &&
            !env.arguments && !env.block)
          site = @unit["dynamic"].find { |r| r["node_id"] == node.node_id }
          next unless site && !site["truncated"]
          choices = {}
          Array(site["unit"] || site["candidates"]).each do |id|
            choices[units[id]["sha256"]] = @eval_texts[id] if @eval_texts[id]
          end
          key = [@unit["path"],@unit["sha256"],site["line"],site["node_id"]]
          @eval_scopes[key] = [tables,choices,saved ? env.name.to_s : !!env,!!node.receiver,seq] unless choices.empty?
          @eval_handler_sources[key] = method_node if method_node && !seq[12].empty? && !choices.empty?
        end
      end
      visit.call(body)
    end

    def ungroup_decision(node)
      while Prism::ParenthesesNode === node && node.body&.body&.one?
        node = node.body.body.first
      end
      node
    end

    def decision_edges(test,tree,&arm)
      test = ungroup_decision(test)
      case test
      when Prism::AndNode, Prism::OrNode
        decision_edges(test.left,tree) do |truth,subtree|
          if truth == (Prism::AndNode === test)
            decision_edges(test.right,subtree,&arm)
          else
            arm.call(truth,subtree)
          end
        end
      when Prism::CallNode
        if test.name == :! && !test.arguments && !test.block && !test.safe_navigation?
          return decision_edges(test.receiver,tree) { |truth,child| arm.call(!truth,child) }
        end
        return unless GenBranch::SOURCE.key?(test.name) && tree.first == "ite"
        left = arm.call(true,tree[4])
        right = arm.call(false,tree[5])
        [left,right] if left && right
      end
    end

    def decision_bytecode(seq)
      return GenBranch.bytecode(seq) unless seq[13].include?([:dup])
      code = thread_guard_branches(local_instructions(seq))
      return GenBranch.bytecode(seq) unless code
      flat = seq.dup
      flat[13] = code
      GenBranch.bytecode(flat)
    end

    def decision_shape(node,tree)
      node = ungroup_decision(node)
      return "leaf" if %w[value boolean].include?(tree.first)
      return unless tree.first == "ite"
      if Prism::AndNode === node || Prism::OrNode === node || (Prism::CallNode === node && node.name == :!)
        return decision_edges(node,tree) { |truth,child| "leaf" if child == ["boolean",truth] }
      end
      unless Prism::IfNode === node || Prism::UnlessNode === node
        return "comparison" if Prism::CallNode === node && GenBranch::SOURCE.key?(node.name) &&
          tree.drop(4) == [["boolean",true],["boolean",false]]
        return
      end
      inverted = Prism::UnlessNode === node
      yes = node.statements.body.first
      no = inverted ? node.else_clause : node.subsequent
      no = no.statements.body.first if Prism::ElseNode === no
      yes,no = no,yes if inverted
      decision_edges(node.predicate,tree) { |truth,child| decision_shape(truth ? yes : no,child) }
    end

    # Leave the legacy GenRuby/GenBranch input intact for contract replay.
    def record_direct(tree,seq,outer,node)
      code = local_instructions(seq)
      case tree.first
      when "ite"
        shape = decision_shape(node,tree)
        if Array === shape
          branches = code.count { |ins| Array === ins && [:branchif,:branchunless].include?(ins.first) }
          negated = code.any? { |ins| GenBranch.logical_not?(ins) }
          shape = ["shared",shape] if negated || branches >= code.count { |ins| ins == [:leave] }
          direct_inputs[proofs.size] = [seq[10].size,outer,shape,code]
          return
        end
        return unless tree.drop(4) == [["boolean",true],["boolean",false]] &&
          Array === code[-2] && GenBranch::YARV.key?(code[-2].first) &&
          code.count { |op| op == [:leave] } == 1
      when "lit","var","bound","neg","magnitude",*GenLocals::OPS.values
      else return
      end
      direct_inputs[proofs.size] = [seq[10].size,outer,code]
    end

    def translation(node, seq)
      p = node.parameters
      return unless p && !p.requireds.empty? && p.requireds.all?(Prism::RequiredParameterNode) &&
                    p.compact_child_nodes == p.requireds && seq[10].take(p.requireds.size) == p.requireds.map(&:name) &&
                    seq[11] == {lead_num: p.requireds.size} && seq[10].uniq.size == seq[10].size
      return unless Prism::StatementsNode === node.body
      return local_translation(node,seq) if node.body.body.size > 1
      return unless node.body.body.one? && seq[10].size == p.requireds.size
      slots = seq[10].each_with_index.to_h { |n,i| [[n,0],i] }
      if (hash = GenHash.source(node.body.body.first,slots))
        code = GenHash.decode(seq)
        return code && [hash,code]
      end
      if (array = GenArray.source(node.body.body.first,slots))
        code = GenArray.decode(seq)
        return code && [array,code]
      end
      if (text = GenText.source(node.body.body.first,slots))
        code = GenText.decode(seq)
        return code && [text,code]
      end
      tree = GenBranch.source(node.body.body.first, p.requireds.map(&:name), &method(:expression))
      program = decision_bytecode(seq)
      return unless tree && program
      return [tree[1],program[1]] if tree.first == "value" && program.first == "ret"
      [tree,program]
    end

    def expression(n, name)
      case n
      when Prism::LocalVariableReadNode
        index = case name
                when Hash then name[[n.name,n.depth]]
                when GenMatcherTranslation::MatcherFrame then name.slot(n.name,n.depth)
                else name.index(n.name) if n.depth.zero?
                end
        return unless index
        index.zero? ? ["var"] : ["bound",index]
      when Prism::IntegerNode then ["lit",n.value]
      when Prism::ParenthesesNode
        expression(n.body.body.first, name) if Prism::StatementsNode === n.body && n.body.body.one?
      when Prism::CallNode
        if %i[min max].include?(n.name) && !n.block && !n.safe_navigation? && !n.arguments &&
            Prism::ArrayNode === n.receiver && n.receiver.elements.size.between?(1,64)
          items = n.receiver.elements.map { |item| expression(item,name) || (return) }
          op = n.name == :min ? "minimum" : "maximum"
          return items.reverse.reduce { |tail,head| [op,head,tail] }
        end
        if %i[succ next].include?(n.name) && !n.block && !n.safe_navigation? && !n.arguments
          arg = expression(n.receiver,name)
          return arg && ["add",arg,["lit",1]]
        end
        if %i[<< >>].include?(n.name) && !n.block && !n.safe_navigation? && n.arguments&.arguments&.one?
          count = n.arguments.arguments.first
          return unless Prism::IntegerNode === count && count.value.abs <= 4096
          divide = n.name == :>> ? count.value >= 0 : count.value < 0
          arg = expression(n.receiver,name)
          return arg && [divide ? "quot" : "mul",arg,["lit",2**count.value.abs]]
        end
        if [:-@,:abs].include?(n.name) && !n.block && !n.safe_navigation? && !n.arguments
          arg = expression(n.receiver,name)
          return arg && [n.name == :abs ? "magnitude" : "neg",arg]
        end
        if [:/, :%].include?(n.name) && !n.block && !n.safe_navigation? && n.arguments&.arguments&.one?
          divisor = n.arguments.arguments.first
          return unless Prism::IntegerNode === divisor && divisor.value.positive?
          arg = expression(n.receiver,name)
          return arg && [n.name == :% ? "rem" : "quot",arg,["lit",divisor.value]]
        end
        op = { :+ =>"add", :- =>"sub", :* =>"mul", :& =>"bitAnd", :| =>"bitOr"}[n.name]
        return unless op && !n.block && !n.safe_navigation? && n.arguments&.arguments&.one?
        a = expression(n.receiver, name)
        b = expression(n.arguments.arguments.first, name)
        [op,a,b] if a && b
      end
    end

    def merge_runtime(data)
      base = units.size
      data.fetch("units").each do |unit|
        unit["dynamic"].each do |call|
          call["unit"] += base if call.key?("unit")
          call["candidates"]&.map! { |index| index + base }
        end
        unit["methods"].each do |entry|
          next unless entry.key?("proof_index")
          tree,code,direct = data.fetch("pairs").fetch(entry["proof_index"])
          if direct
            restored = direct.last.map do |ins|
              next ins.to_sym if String === ins && ins.start_with?("label_")
              op,*args = ins
              [op.to_sym,*args.map do |arg|
                next arg.to_sym if String === arg && arg.start_with?("label_")
                next arg unless Hash === arg
                fields = arg.transform_keys(&:to_sym)
                fields[:mid] = fields[:mid].to_sym if String === fields[:mid]
                fields
              end]
            end
            direct_inputs[proofs.size] = [*direct[0...-1],restored]
          end
          entry["proof_index"] = proofs.size
          proofs << [entry,tree,code]
        end
        units << unit
      end
    end

    def coverage
      names = RubyVM::INSTRUCTION_NAMES
      observed = opcodes.keys
      subset = %w[newrange opt_newarray_send opt_duparray_send opt_str_freeze opt_str_uminus opt_succ opt_ltlt opt_aref_with opt_aref opt_nil_p opt_length opt_size opt_empty_p putnil jump swap setlocal_WC_0 getlocal_WC_0 getlocal_WC_1 putobject putobject_INT2FIX_0_ putobject_INT2FIX_1_ opt_plus opt_minus opt_mult opt_and opt_or leave dup pop topn opt_case_dispatch branchif branchunless opt_send_without_block opt_mod opt_div opt_lt opt_gt opt_ge opt_le opt_eq opt_neq opt_not putstring putchilledstring objtostring anytostring concatstrings newarray duparray splatarray concattoarray pushtoarray]
      {"runtime"=>RUBY_DESCRIPTION,"catalog"=>names,"counts"=>opcodes,
       "unseen"=>names - observed, "uncatalogued"=>observed - names,
       "translation_subset"=>subset & names, "outside_translation_subset"=>names - subset,
       "semantics"=>"unknown"}
    end
  end
end

# frozen_string_literal: true
require_relative "gen_matcher_dsl"
module RailsFormal
  module GenMatcherTranslation
    def self.identity(seq)
      {"location"=>seq[4].fetch(:code_location),
       "iseq_digest"=>Digest::SHA256.hexdigest(Marshal.dump(seq[10..13]))}
    end

    def matcher_sequence(block)
      loc = block.location
      @methods[[loc.start_line,loc.start_column,loc.end_line,loc.end_column,:block]]
    end

    def block_names(block, seq, locals: false)
      return unless seq && seq[12].empty?
      params = block.parameters
      return [] if !params && seq[10].empty? && seq[11].empty?
      table = block.locals
      if locals && GenMatcherDsl.numbered?(block)
        # Prism records first use (e.g. diff = _1 - target); YARV reserves
        # the argument slot before every block-local variable.
        names = [:_1]
        table = names + (table - names)
      else
        return unless Prism::BlockParametersNode === params && (locals || params.locals.empty?)
        p = params.parameters
        return unless p && p.compact_child_nodes == p.requireds && p.requireds.all?(Prism::RequiredParameterNode)
        names = p.requireds.map(&:name)
      end
      expected = {lead_num: names.size}
      expected[:ambiguous_param0] = true if names.one?
      names if seq[11] == expected && seq[10] == table &&
        (locals ? seq[10].take(names.size) == names : seq[10] == names)
    end

    class MatcherFrame < Array
      def initialize(names,captures)
        super(names)
        @captures = captures
      end

      def slot(name,depth)
        index(name) if depth == (@captures.include?(name) ? 1 : 0)
      end
    end

    def matcher_guard(node,frame)
      case node
      when Prism::ParenthesesNode
        body = node.body
        matcher_guard(body.body.first,frame) if Prism::StatementsNode === body && body.body.one?
      when Prism::AndNode, Prism::OrNode
        left = matcher_guard(node.left,frame)
        right = matcher_guard(node.right,frame)
        [Prism::AndNode === node ? "both" : "either",left,right] if left && right
      else
        local_predicate(node,frame)
      end
    end

    def matcher_locals(inner,seq,names,captures)
      frame = MatcherFrame.new(names,captures)
      assignments = inner.body.body[0...-1].map do |statement|
        guard = GenMatcherDsl.early_exit(statement)
        unless guard
          assignment = local_assignments([statement],frame)
          return unless assignment
          next assignment.first
        end
        predicate,result,inverted = guard
        test = matcher_guard(predicate,frame)
        return unless test
        if (out = local_predicate(result,frame))
          next [:early_test,["earlyTest",test,inverted,*out.drop(1)]]
        end
        return unless Prism::TrueNode === result || Prism::FalseNode === result
        [:early,["early",test,inverted,Prism::TrueNode === result]]
      end
      return unless assignments && frame == names + seq[10].drop(1) && frame.uniq.size == frame.size
      terminal = GenMatcherDsl.terminal_value(inner.body)
      return unless terminal
      value = local_predicate(terminal,frame)
      return unless value
      flat = seq.dup
      flat[10] = frame
      code = local_instructions(seq)
      return unless code.last == [:leave]
      mapped = code[0...-1].map do |op|
        next op unless Array === op && %i[getlocal_WC_0 getlocal_WC_1 setlocal_WC_0].include?(op.first)
        scope = op.first == :getlocal_WC_1 ? captures : seq[10]
        return unless op.size == 2 && Integer === op.last && op.last.between?(3,scope.size+2)
        name = scope.fetch(scope.size+2-op.last)
        index = frame.index(name)
        return unless index
        [op.first == :setlocal_WC_0 ? :setlocal_WC_0 : :getlocal_WC_0,frame.size+2-index]
      end
      local_pair(mapped,flat,assignments,value,original:code,inner:seq[10].size,outer:captures.size)
    rescue KeyError,ArgumentError
      nil
    end

    def matcher_nodes
      @matcher_nodes ||= {}
    end

    def record_matcher(node)
      return unless node.name == :define && %w[RSpec::Matchers ::RSpec::Matchers].include?(node.receiver&.slice)
      args = node.arguments&.arguments
      symbol = args.first if args&.one? && Prism::SymbolNode === args.first
      entry = {"kind"=>"matcher_block","name"=>symbol&.unescaped,"line"=>node.location.start_line,
               "status"=>"unknown","scope"=>"integer_block_body","dispatch"=>"unknown"}
      @unit["methods"] << entry
      outer = node.block
      return unless symbol
      if Prism::BlockNode === outer && Prism::StatementsNode === outer.body
        @matcher_helpers ||= {}.compare_by_identity
        outer.body.body.grep(Prism::DefNode).each do |helper|
          @matcher_helpers[helper] = symbol.unescaped unless helper.receiver
        end
      end
      calls,hooks = GenMatcherDsl.bodies(outer)
      return unless calls
      # A body-level proof says nothing about code run while formatting failures.
      entry["unmodeled_hooks"] = hooks unless hooks.empty?
      template = entry.dup
      calls.each_with_index do |call,i|
        row = i.zero? ? entry : template.dup
        @unit["methods"] << row unless i.zero?
        row["method"] = call.name == :match ? "matches?" : "does_not_match?"
        record_matcher_body(outer,call,row)
        matcher_nodes[row["proof_index"]] = node if row["proof_index"]
      end
    end

    def record_matcher_body(outer,call,entry)
      inner = call.block
      return unless Prism::BlockNode === inner && Prism::StatementsNode === inner.body && inner.body.body.size.between?(1,128)
      seq = matcher_sequence(inner)
      entry.merge!(GenMatcherTranslation.identity(seq)) if seq
      actual = block_names(inner,seq,locals:true)
      captures = block_names(outer,matcher_sequence(outer))
      return unless actual&.one? && captures
      names = actual + captures
      return unless names.uniq.size == names.size
      exits = inner.body.body[0...-1].map { |stmt| GenMatcherDsl.early_exit(stmt) }
      if exits.any?(&:nil?)
        pair = matcher_locals(inner,seq,names,captures)
        return unless pair
        entry.merge!("arity"=>names.size,"parameters"=>names.map(&:to_s),"proof_index"=>proofs.size,"status"=>"pending")
        proofs << [entry,*pair]
        return
      end
      return unless seq[10] == actual
      slots = names.each_with_index.to_h { |n,i| [[n,i.zero? ? 0 : 1],i] }
      terminal = GenMatcherDsl.terminal_value(inner.body)
      return unless terminal
      tree = GenHash.source(terminal,slots) || GenArray.source(terminal,slots) || GenText.source(terminal,slots) || GenBranch.source(terminal,slots,&method(:expression))
      exits.reverse_each do |predicate,value,inverted|
        out = GenBranch.source(value,slots,&method(:expression))
        return unless tree && out && %w[interval ite not boolean].include?(out.first)
        yes,no = inverted ? [tree,out] : [out,tree]
        tree = GenBranch.condition(predicate,slots,yes,no,&method(:expression))
      end
      return unless tree && %w[interval ite not boolean text array hash].include?(tree.first)
      # Flatten only the two checked lexical frames, actual first.
      flat = seq.dup
      flat[10] = names
      flat[13] = seq[13].map do |op|
        next op unless Array === op
        case op.first
        when :getlocal_WC_0
          return unless op == [:getlocal_WC_0,3]
          [:getlocal_WC_0,names.size+2]
        when :getlocal_WC_1
          return unless op.size == 2 && op[1].between?(3,captures.size+2)
          [:getlocal_WC_0,op[1]]
        else op
        end
      end
      flat[13] = flat[13].reject { |ins| ins == [:nop] }
      entry["scope"] = "literal_hash_key" if tree.first == "hash"
      entry["scope"] = GenText.scope(tree) if tree.first == "text"
      entry["scope"] = "optional_integer_array" if tree.first == "array"
      code = case tree.first
             when "hash" then GenHash.decode(flat)
             when "text" then GenText.decode(flat)
             when "array" then GenArray.decode(flat)
             else decision_bytecode(flat)
             end
      return unless code
      entry.merge!("arity"=>names.size,"parameters"=>names.map(&:to_s),"proof_index"=>proofs.size,"status"=>"pending")
      record_direct(tree,seq,captures.size,inner.body.body.first) if inner.body.body.one?
      proofs << [entry,tree,code]
    end
  end
end

# frozen_string_literal: true
require_relative "yarv_source_bridge"
require_relative "yarv_array_expression"

require_relative "yarv_class_matcher"

module RailsFormal
  # A certificate covers the match block, not registration or RSpec dispatch.
  module YarvMatcherBridge
    module_function
    B = YarvSourceBridge
    IMPORT = CrubyYarvImporter

    def outcome_mode?(info)
      %w[integer_rspec_match_outcomes integer_rspec_class_outcomes].include?(info["scope"])
    end

    def sole_call(body,name)
      raise ArgumentError unless Prism::StatementsNode === body && body.body.one?
      call = body.body.first
      raise ArgumentError unless Prism::CallNode === call && call.name == name &&
        !call.safe_navigation? && Prism::BlockNode === call.block
      call
    end

    def parameters(block)
      params = block.parameters
      return [] unless params
      raise ArgumentError unless Prism::BlockParametersNode === params && params.locals.empty?
      inner = params.parameters
      return [] unless inner
      raise ArgumentError unless inner.compact_child_nodes == inner.requireds &&
        inner.requireds.all? { |arg| Prism::RequiredParameterNode === arg }
      inner.requireds.map(&:name)
    end

    def extract(source)
      ast = Prism.parse(source)
      raise ArgumentError unless ast.success?
      outer = sole_call(ast.value.statements,:define)
      raise ArgumentError unless %w[RSpec::Matchers ::RSpec::Matchers].include?(outer.receiver&.slice)
      args = outer.arguments&.arguments
      raise ArgumentError unless args&.one? && Prism::SymbolNode === args.first
      captures = parameters(outer.block)
      raise ArgumentError unless outer.block.locals == captures
      body = outer.block.body
      raise ArgumentError unless Prism::StatementsNode === body
      blocks = {}
      body.body.each do |inner|
        raise ArgumentError unless Prism::CallNode === inner && !inner.receiver && !inner.arguments &&
          !inner.safe_navigation? && Prism::BlockNode === inner.block &&
          %i[match match_when_negated].include?(inner.name) && !blocks.key?(inner.name)
        actual = parameters(inner.block)
        raise ArgumentError unless actual.one? && inner.block.locals.take(1) == actual &&
          Prism::StatementsNode === inner.block.body
        names = captures + inner.block.locals
        raise ArgumentError unless names.uniq == names
        blocks[inner.name] = [actual,inner.block]
      end
      raise ArgumentError unless blocks.key?(:match)
      [args.first.unescaped,captures,blocks]
    end

    def child(parent,mid,count)
      sends = parent.fetch(13).select { |i| Array === i && i.first == :send && i[1][:mid] == mid }
      raise ArgumentError unless sends.one?
      _,meta,block = sends.first
      raise ArgumentError unless meta[:mid] == mid && meta[:orig_argc] == count &&
        Array === block && block[9] == :block
      block
    end

    def prepare_blocks(source,outcomes:false,constructor_outcomes:outcomes)
      ast = Prism.parse(source)
      raise ArgumentError unless ast.success? && ast.value.statements.body.one?
      node = ast.value.statements.body.first
      if Prism::ClassNode === node
        return YarvClassMatcher.new(source,node,outcomes:outcomes,constructor_outcomes:constructor_outcomes).prepare
      end
      name,captures,blocks = extract(source)
      compiled = RubyVM::InstructionSequence.compile(source,"<matcher>","<matcher>",1,
        inline_const_cache:false,peephole_optimization:false,specialized_instruction:true)
      outer = child(compiled.to_a,:define,1)
      raise ArgumentError unless outer[10] == captures && outer[12] == [] &&
        outer[11].fetch(:lead_num,0) == captures.size &&
        (outer[11].keys - [:lead_num,:ambiguous_param0]).empty?
      sends = outer[13].grep(Array).select { |op| op.first == :send }
      raise ArgumentError unless sends.map { |op| op[1][:mid] } == blocks.keys
      blocks.to_h do |mid,(actual,block)|
        inner = child(outer,mid,0)
        raise ArgumentError unless inner[4][:node_id] == block.node_id
        params = captures + actual
        names = captures + block.locals
        scope = names.each_with_index.to_h { |n,i| [n,[i,i < params.size ? :int : nil]] }
        root = B.sole_expression(block.body)
        array = !outcomes && Prism::CallNode === root && Prism::ArrayNode === B.sole_expression(root.receiver)
        if array
          raise ArgumentError unless block.locals == actual
          tree = YarvArrayExpression.translate(root,scope)
          raw = YarvArrayExpression.raw_block(inner,actual,captures:captures.size)
        else
          tree = B.decision(block.body,scope,outcomes:outcomes ? :predicate : false)
          raw = B.check_block(inner,actual,branches:true,locals:block.locals,captures:captures.size,integer_unary:true)
        end
        imported = IMPORT.import_block(inner,params.map(&:to_s),block.body.slice,captures:captures,integer_unary:!array)
        code = imported.fetch("instructions")
        generator = outcomes ? B.method(:branch_outcome_proof) : B.method(:decision_proof)
        proof = array ? YarvArrayExpression.proof(tree,imported,raw,actual,captures:captures.size) :
          generator.call(tree,code,raw,names.size,params.size,captures:captures.size)
        info = {"scope"=>outcomes ? "integer_rspec_match_outcomes" : "integer_rspec_match_block",
         "matcher"=>name,"params"=>params.map(&:to_s),"captures"=>captures.map(&:to_s),
         "local_slots"=>block.locals.size,"line"=>block.location.start_line,"runtime"=>imported["runtime"],
         "source_sha256"=>Digest::SHA256.hexdigest(source),
         "iseq_sha256"=>Digest::SHA256.hexdigest(compiled.to_binary),
         "instructions"=>code}
        info["array_matcher"] = true if array
        info["array_index"] = true if array && tree[1]
        info["array_empty"] = true if array && tree[3] == :empty?
        info["array_include"] = true if array && tree[3] == :include?
        info["array_test"] = IMPORT::ARRAY_TESTS[tree[3]] if array && IMPORT::ARRAY_TESTS.key?(tree[3])
        [mid,[info.merge("block"=>mid.to_s),proof]]
      end
    end

    def prepare(source,outcomes:false)
      blocks = prepare_blocks(source,outcomes:outcomes)
      info,proof = blocks.fetch(:match)
      if blocks.key?(:match_when_negated)
        negative,body = blocks.fetch(:match_when_negated)
        info = info.merge("match_when_negated"=>negative)
        proof += "\nnamespace Negated\n#{body}\nend Negated\n"
      end
      proof = YarvArrayExpression.support + "\n" + proof if blocks.values.any? { |entry| entry.first["array_matcher"] }
      [info,proof]
    end

    def analyze(source:,dir:,outcomes:false)
      info,proof = prepare(source,outcomes:outcomes)
      base = GenAudit.base("CrubyYarvSemantics")
      if outcomes
        %w[yarv_outcomes.lean yarv_outcome_paths.lean].each do |file|
          base << "\n" << File.read(File.join(__dir__,file),encoding:"UTF-8")
        end
      end
      cert = GenAudit.verify(dir,"matcher_yarv.lean",base + "\n" + proof)
      info.merge("status"=>cert.fetch("status"),"certificate"=>cert)
    rescue ArgumentError, KeyError, IndexError, SyntaxError, IMPORT::UnsupportedInstructionError
      {"status"=>"unknown","reason"=>"unsupported matcher declaration or block"}
    end
  end
end

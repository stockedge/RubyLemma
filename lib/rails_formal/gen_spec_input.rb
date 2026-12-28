# frozen_string_literal: true
require_relative "gen_loop_control"

module RailsFormal
  class GenSpecInput < Prism::Visitor
    attr_reader :examples

    def initialize
      @examples = []
    end

    def visit_call_node(node)
      if %i[it example specify fit fexample fspecify].include?(node.name) && !node.receiver
        throw :unsupported unless Prism::BlockNode === node.block && !node.block.parameters
        examples << node.block
      end
      super
    end

    def frames(root)
      index = Hash.new { |h,k| h[k] = [] }
      visit = lambda do |iseq|
        frame = iseq.to_a
        index[frame[4][:code_location]] << frame if frame[9] == :block
        iseq.each_child { |child| visit.call(child) }
      end
      visit.call(root)
      index
    end

    def normalized(raw)
      labels = {}
      ops = []
      raw.each do |op|
        next if Integer === op || [:RUBY_EVENT_B_CALL,:RUBY_EVENT_LINE].include?(op)
        if Symbol === op && op.match?(/\Alabel_\d+\z/)
          labels[op] = ops.length
        else
          throw :unsupported unless Array === op
          ops << op
        end
      end
      ops.map do |op|
        next op unless [:jump,:branchif,:branchunless].include?(op.first)
        [op.first,labels.fetch(op.last) { throw :unsupported }]
      end
    end

    def extract(block,index)
      loc = block.location
      key = [loc.start_line,loc.start_column,loc.end_line,loc.end_column]
      throw :unsupported unless index[key].one? && Prism::StatementsNode === block.body
      frame = index[key].first
      nodes = block.body.body
      outer = nodes.last
      throw :unsupported unless Prism::CallNode === outer && %i[to not_to to_not].include?(outer.name) &&
        !outer.safe_navigation? && !outer.block && outer.arguments&.arguments&.one?
      call = outer.receiver
      throw :unsupported unless Prism::CallNode === call && call.name == :expect &&
        !call.receiver && !call.block && call.arguments&.arguments&.one?
      arg = call.arguments.arguments.first
      src = (nodes[0...-1] + [arg]).map(&:slice).join("\n")
      compiled = RubyVM::InstructionSequence.compile(src)
      standalone = compiled.to_a
      throw :unsupported unless frame[10] == standalone[10] && frame[12].empty? && frame[4][:arg_size].zero?
      raw = frame.last
      send_op = [:opt_send_without_block,{mid: :expect,flag:20,orig_argc:1}]
      throw :unsupported unless raw.count(send_op) == 1
      prefix = raw.take(raw.index(send_op))
      throw :unsupported unless prefix.count([:putself]) == 1
      prefix.delete([:putself])
      prefix.delete([:nop])
      throw :unsupported unless normalized(prefix + [[:leave]]) == normalized(standalone.last)
      [src,compiled,{"location"=>key,"sha256_input"=>Digest::SHA256.hexdigest(src)}]
    end

    def self.check(source,dir,expected:,compiled:nil)
      catch(:unsupported) do
        parsed = Prism.parse(source)
        throw :unsupported unless parsed.success?
        scanner = new
        scanner.visit(parsed.value)
        throw :unsupported unless Array === expected && !expected.empty? && expected.size == scanner.examples.size
        root = compiled || RubyVM::InstructionSequence.compile(source)
        throw :unsupported unless RubyVM::InstructionSequence === root
        index = scanner.frames(root)
        expressions,programs,sites = scanner.examples.map { |block| scanner.extract(block,index) }.transpose
        proof = GenLoopControl.check(expressions,dir,compiled:programs,expected:expected)
        return proof.merge("sites"=>sites,"scope"=>"example_integer_inputs",
                           "sha256_source"=>Digest::SHA256.hexdigest(source),"whole_program"=>"unknown")
      end
      {"status"=>"unknown","reason"=>"unsupported_or_mismatched_example_input"}
    rescue SyntaxError, EncodingError, ArgumentError
      {"status"=>"unknown","reason"=>"invalid_example_input"}
    end
  end
end

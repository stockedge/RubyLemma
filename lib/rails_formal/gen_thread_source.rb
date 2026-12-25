# frozen_string_literal: true
module RailsFormal
  # Candidate only: constant resolution, scheduling granularity and Ruby method
  # dispatch are not established by a syntax tree.
  class GenThreadSource
    def initialize
      @memory, @locks, @handles, @delta = {}, [], {}, Hash.new(0)
    end

    def call?(node,name)
      Prism::CallNode === node && node.name == name && !node.safe_navigation? && !node.arguments
    end

    def constructor?(node,klass)
      call?(node,:new) && Prism::ConstantReadNode === node.receiver && node.receiver.name == klass
    end

    def local(node,depth)
      throw :unsupported unless Prism::LocalVariableReadNode === node && node.depth == depth
      node.name.to_s
    end

    def worker(block,depth)
      throw :unsupported unless Prism::BlockNode === block && !block.parameters &&
        Prism::StatementsNode === block.body && depth <= 32
      block.body.body.flat_map do |n|
        if Prism::LocalVariableOperatorWriteNode === n
          key = n.name.to_s
          throw :unsupported unless n.depth == depth && @memory.key?(key) &&
            [:+,:-].include?(n.binary_operator) && Prism::IntegerNode === n.value
          amount = n.binary_operator == :+ ? n.value.value : -n.value.value
          @delta[key] += amount
          [["read",key],["inc",amount],["write",key]]
        elsif call?(n,:synchronize)
          lock = local(n.receiver,depth)
          throw :unsupported unless @locks.include?(lock)
          [["lock",lock],*worker(n.block,depth+1),["unlock",lock]]
        elsif (call?(n,:lock) || call?(n,:unlock)) && !n.block
          lock = local(n.receiver,depth)
          throw :unsupported unless @locks.include?(lock)
          [[n.name.to_s,lock]]
        else
          throw :unsupported
        end
      end
    end

    def argument(node,name)
      throw :unsupported unless Prism::CallNode === node && node.name == name &&
        !node.safe_navigation? && !node.block && node.arguments&.arguments&.one?
      node.arguments.arguments.first
    end

    def extract(body,example: false)
      return unless Prism::StatementsNode === body
      catch(:unsupported) do
        joined = []
        expected = {}
        body.body.each_with_index do |n,i|
          if Prism::LocalVariableWriteNode === n && n.depth.zero? && joined.empty?
            key,v = n.name.to_s,n.value
            return if @memory.key?(key) || @locks.include?(key) || @handles.key?(key)
            if constructor?(v,:Thread)
              @handles[key] = worker(v.block,1)
            elsif !@handles.empty?
              return
            elsif Prism::IntegerNode === v
              @memory[key] = v.value
            elsif constructor?(v,:Mutex) && !v.block
              @locks << key
            else
              return
            end
          elsif (call?(n,:join) || call?(n,:value)) && !n.block
            joined << local(n.receiver,0)
          elsif example && Prism::CallNode === n && i == body.body.size-1
            matcher = argument(n,:to)
            value = argument(matcher,:eq)
            key = local(argument(n.receiver,:expect),0)
            return if matcher.receiver || n.receiver.receiver || !@memory.key?(key) || !(Prism::IntegerNode === value)
            expected[key] = value.value
          elsif i != body.body.size-1 || !@memory.key?(local(n,0))
            return
          end
        end
        return unless @handles.size >= 2 && joined.sort == @handles.keys.sort
        final = @memory.to_h { |k,v| [k,v+@delta[k]] }
        return {"threads"=>@handles.values,"memory"=>@memory,"final"=>{"memory"=>final.merge(expected)}}
      end
      nil
    end
  end
end

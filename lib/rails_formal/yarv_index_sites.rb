# frozen_string_literal: true
require "prism"
require "digest/sha2"

module RailsFormal
  module YarvIndexSites
    module_function

    def each_site(source,on_eval:nil)
      tree = Prism.parse(source)
      raise ArgumentError,"cannot parse indexed source" unless tree.success?
      stack = [tree.value]
      until stack.empty?
        node = stack.pop
        stack.concat(node.compact_child_nodes)
        if on_eval && Prism::CallNode === node && %i[eval class_eval module_eval instance_eval].include?(node.name) && !node.block
          arg = node.arguments&.arguments&.first
          on_eval.call(node,arg) if arg && !(Prism::SplatNode === arg || Prism::KeywordHashNode === arg)
        end
        ops = case node
              when Prism::IndexOperatorWriteNode
                {"[]"=>"beginUpdate","[]="=>"finishUpdate"}
              when Prism::CallNode
                next unless %i[[] []=].include?(node.name)
                {node.name.to_s=>(node.name == :[] ? "read" : "write")}
              else next
              end
        next unless node.receiver && node.opening_loc&.slice == "[" && !node.block
        args = node.arguments&.arguments || []
        next unless args.size == (ops["[]="] == "write" ? 2 : 1)
        next if Prism::SplatNode === args.first || Prism::KeywordHashNode === args.first
        yield node,ops
      end
    end

    def rewrite(source,path)
      changes = Hash.new { |h,k| h[k] = [] }
      digest = Digest::SHA256.hexdigest(source)
      wrap = lambda do |loc,fn,site|
        changes[loc.start_offset] << [1,-loc.end_offset,"::RailsFormal::YarvIndexHook.#{fn}(("]
        changes[loc.end_offset] << [0,-loc.start_offset,"),#{path.dump},#{site.start_offset},#{site.start_line},#{digest.dump})"]
      end
      on_eval = ->(node,arg) { wrap.call(arg.location,"generated",node.message_loc) }
      each_site(source,on_eval:on_eval) do |node,_|
        wrap.call(node.receiver.location,"wrap",node.opening_loc)
      end
      return if changes.empty?
      data = source.b
      changes.keys.sort.reverse_each { |i| data.insert(i,changes[i].sort.map(&:last).join.b) }
      data.force_encoding(source.encoding)
    end
  end
end

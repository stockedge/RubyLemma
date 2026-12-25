# frozen_string_literal: true
module RailsFormal
  module GenHash
    module_function

    def key(value)
      symbol = Symbol === value
      return unless symbol || String === value
      text = symbol ? value.to_s : value
      return unless text.bytesize <= 128 && (text.ascii_only? || (text.encoding == Encoding::UTF_8 && text.valid_encoding?))
      [symbol ? 1 : 0,*text.bytes]
    end

    def source(node,slots)
      return unless Prism::CallNode === node && !node.block && !node.safe_navigation?
      read = node.name == :key? ? node : node.receiver
      return unless Prism::CallNode === read && !read.block && !read.safe_navigation? &&
        read.arguments && (read.name == :fetch ? read.arguments.arguments.size.between?(1,2) : read.arguments.arguments.one?) && Prism::LocalVariableReadNode === read.receiver &&
        slots[[read.receiver.name,read.receiver.depth]] == 0
      k = read.arguments.arguments.first
      return unless Prism::SymbolNode === k || Prism::StringNode === k
      id = key(k.unescaped)
      return unless id
      id[0] = 1 if Prism::SymbolNode === k
      return ["hash",id,"present"] if read == node
      return unless [:[],:fetch].include?(read.name)
      access = ["bracket"]
      if read.name == :fetch
        arg = read.arguments.arguments[1]
        fallback = Prism::NilNode === arg ? ["nil"] : GenArray.operand(arg,slots)
        return if arg && !fallback
        access = arg ? ["fallback",fallback] : ["strict"]
      end
      return ["hash",id,"nilValue",nil,access] if node.name == :nil? && !node.arguments
      return unless [:==,:!=].include?(node.name) && node.arguments&.arguments&.one?
      rhs = node.arguments.arguments.first
      value = Prism::NilNode === rhs ? ["nil"] : GenArray.operand(rhs,slots)
      ["hash",id,node.name == :== ? "equal" : "different",value,access] if value
    end

    def decode(seq)
      return unless seq[12].empty?
      ops = seq[13].reject { |v| Integer === v || (Symbol === v && v.to_s.start_with?("RUBY_EVENT_")) }
      size = seq[10].size
      return unless ops.pop == [:leave] && ops.shift == [:getlocal_WC_0,size+2] && ops.all?(Array)
      literal = ops.shift
      return unless literal && (id = key(literal[1]))
      info = {mid: :[],flag: 16,orig_argc: 1}
      access = ["bracket"]
      if literal.first == :opt_aref_with
        return unless literal.size == 3 && id.first.zero? && literal[2] == info
      else
        return unless literal.size == 2 && [:putobject,:putstring,:putchilledstring].include?(literal.first)
        return [id,"present"] if ops == [[:opt_send_without_block,info.merge(mid: :key?)]]
        if ops.first == [:opt_send_without_block,info.merge(mid: :fetch)]
          ops.shift
          access = ["strict"]
        elsif ops[1] == [:opt_send_without_block,info.merge(mid: :fetch,orig_argc: 2)]
          arg = ops.shift
          fallback = arg == [:putnil] ? ["nil"] : GenArray.decode_operand(arg,size)
          return unless fallback
          ops.shift
          access = ["fallback",fallback]
        else
          return unless ops.shift == [:opt_aref,info]
        end
      end
      return [id,"nilValue",nil,access] if ops == [[:opt_nil_p,{mid: :nil?,flag:16,orig_argc:0}]]
      return unless ops.size == 2 && [:==,:!=].include?(GenBranch.comparison_method(ops.last))
      value = ops.first == [:putnil] ? ["nil"] : GenArray.decode_operand(ops.first,size)
      [id,ops.last.first == :opt_eq ? "equal" : "different",value,access] if value
    end

    def render(parts,code)
      id,test,value,access = parts
      mode = case access&.first
             when "strict" then ".strict"
             when "fallback"
               v = access.last == ["nil"] ? "none" : "(some #{GenArray.scalar(access.last)})"
               "(.fallback #{v})"
             else ".bracket"
             end
      k = id.map { |n| Integer(n) }
      raise ArgumentError unless %w[present nilValue equal different].include?(test)
      arg = value && (value == ["nil"] ? "none" : "(some #{GenArray.scalar(value)})")
      return "GenHash.Source.mk #{mode} #{k} (.#{test} #{arg})" unless code
      return "[.has #{k}]" if test == "present"
      op = {"nilValue"=>"nilCheck","equal"=>"eq","different"=>"ne"}.fetch(test)
      "[.read #{mode} #{k}, .#{op} #{arg}]"
    end
  end
end

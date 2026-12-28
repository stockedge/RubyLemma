# frozen_string_literal: true
require_relative "gen_spec_input"

module RailsFormal
  module GenArgumentCode
    module_function

    def program(block,frame)
      statements = block.body.body
      outer = statements.last
      matcher = outer.arguments.arguments.first
      args = matcher.arguments&.arguments || []
      throw :unsupported unless frame[10] == block.locals && frame[12].empty?
      raw = frame.last.reject { |v| Integer === v || [:RUBY_EVENT_LINE,:RUBY_EVENT_B_RETURN].include?(v) }
      start = raw.index([:opt_send_without_block,{mid: :expect,flag:20,orig_argc:1}])
      throw :unsupported unless start && raw.last == [:leave] &&
        raw[-2] == [:opt_send_without_block,{mid:outer.name,flag:16,orig_argc:1}]
      fragment = raw[(start+1)...-2]
      throw :unsupported unless fragment.first == [:putself]
      # Recompile the original prefix to preserve local slot numbering.
      source = (statements[0...-1] + [matcher]).map(&:slice).join("\n")
      compiled = RubyVM::InstructionSequence.compile(source).to_a
      throw :unsupported unless compiled[10] == block.locals && compiled[12].empty?
      tail = compiled.last
      receiver = tail.rindex([:putself])
      throw :unsupported unless receiver
      scanner = GenSpecInput.new
      ops = scanner.normalized(fragment)
      throw :unsupported unless ops == scanner.normalized(tail[receiver...-1])
      call = ops.pop
      throw :unsupported unless call.first == :opt_send_without_block &&
        call.last[:mid] == matcher.name && call.last[:orig_argc] == args.size
      ops.shift
      throw :unsupported if ops.size + args.size + 2 > 512
      ops = ops.map do |op|
        GenBranchInput::JUMPS.include?(op.first) ? [op.first,op.last - 1] : op
      end
      yield render_ops(ops,block,raw:true),fragment[1...-1] if block_given?
      render_ops(GenBranchInput.normalize_guards(ops),block)
    end

    def render_ops(ops,block,raw:false)
      ops.each_with_index.map do |op,pc|
        next ".dup" if raw && op == [:dup]
        next ".pop" if raw && op == [:pop]
        name,arg = op
        if name == :getlocal_WC_0
          slot = block.locals.size + 2 - arg
          throw :unsupported unless slot.between?(0,block.locals.size-1)
          next ".load #{slot}"
        end
        if GenBranchInput::CMP.key?(name)
          throw :unsupported unless arg == {mid:GenBranchInput::CMP[name],flag:16,orig_argc:1}
          next ".#{name.to_s.delete_prefix('opt_')}"
        end
        jump = {branchif:"brTrue",branchunless:"brFalse",jump:"jump"}[name]
        if jump
          target = arg
          throw :unsupported unless target.between?(pc+1,ops.size)
          next ".#{jump} #{target}"
        end
        GenInputBytecode.decode(op) || throw(:unsupported)
      end
    end

    def theorem(i,ops,slots,values)
      # Pop in reverse order into fresh slots, keeping the original locals intact.
      stores = values.each_index.reverse_each.map { |j| ".store #{slots+j}" }
      code = ops + stores + [".push (0)",".leave"]
      result = values.map { |n| "some (#{n})" }.join(", ")
      <<~LEAN
        set_option maxRecDepth 4096 in
        theorem argumentCompilation#{i} :
            (controlSource#{i}.bind (fun pair =>
              runBranch [#{code.join(", ")}] #{code.size} 0 [] (pair.2 ++ List.replicate #{values.size} none))) =
            (controlSource#{i}.map (fun pair => ((0 : Int), pair.2 ++ [#{result}]))) := by decide
      LEAN
    end
  end
end

# frozen_string_literal: true
require_relative "gen_argument_preservation"

module RailsFormal
  module GenConditionalArguments
    extend GenArgumentPreservation
    extend self

    def term(node,locals,depth=0)
      return super unless Prism::IfNode === node || Prism::UnlessNode === node || Prism::CaseNode === node
      throw :unsupported if depth >= 64
      child = ->(n) { term(n,locals,depth+1) }
      return GenBranchInput.guard_case(node,depth,model:true,&child) if Prism::CaseNode === node
      guard = GenBranchInput.guard_expr(node.predicate,depth+1,model:true,&child)
      yes,no = GenBranchInput.guard_arms(node).map(&child)
      "lower (#{guard}) (#{yes}) (#{no})"
    end

    def opcode(op)
      case op
      when ".lt", ".le", ".eq", ".ge", ".gt" then ".cmp #{op}"
      when /\A[.](jump|brFalse|brTrue) \d+\z/ then op
      else ".step (#{super})"
      end
    end

    def label_id(sym)
      throw :unsupported unless Symbol === sym && sym.match?(/\Alabel_(0|[1-9][0-9]*)\z/)
      sym.to_s.delete_prefix("label_")
    end

    # Serialize the fragment before slot arithmetic, call decoding or label resolution.
    def operand_insn(op)
      return ".mark #{label_id(op)}" if Symbol === op
      name,arg = op
      case name
      when :dup,:pop,:putobject_INT2FIX_0_,:putobject_INT2FIX_1_
        throw :unsupported unless op.size == 1
        ".#{name}"
      when :branchif,:branchunless,:jump
        throw :unsupported unless op.size == 2
        ".#{name} #{label_id(arg)}"
      when :getlocal_WC_0,:putobject
        throw :unsupported unless op.size == 2 && Integer === arg
        return ".putobject (#{arg})" if name == :putobject
        throw :unsupported if arg.negative?
        ".getlocal_WC_0 #{arg}"
      when :opt_plus,:opt_minus,:opt_mult,:opt_div,:opt_mod,:opt_send_without_block,
           :opt_lt,:opt_le,:opt_eq,:opt_ge,:opt_gt
        throw :unsupported unless op.size == 2 && Hash === arg &&
          arg.keys.sort == [:flag,:mid,:orig_argc] &&
          [:+,:-,:*,:/,:%,:+@,:-@,:<,:<=,:==,:>=,:>].include?(arg[:mid]) &&
          [arg[:flag],arg[:orig_argc]].all? { |n| Integer === n && n >= 0 }
        ".#{name} #{arg[:mid].to_s.bytes.inspect} #{arg[:flag]} #{arg[:orig_argc]}"
      else throw :unsupported
      end
    end

    def labeled_ops(fragment,raw)
      pc = 0
      result = fragment.map do |op|
        next ".mark #{label_id(op)}" if Symbol === op
        entry = raw.fetch(pc) { throw :unsupported }
        pc += 1
        case op.first
        when :branchif then entry = ".plain (.brTrue #{label_id(op.last)})"
        when :branchunless then entry = ".plain (.brFalse #{label_id(op.last)})"
        when :jump then entry = ".plain (.jump #{label_id(op.last)})"
        end
        ".emit (#{entry})"
      end
      throw :unsupported unless pc == raw.size
      result
    end

    # Project every instruction independently of the Ruby fragment boundaries.
    def frame_ops(frame)
      frame.last.filter_map do |op|
        next if Integer === op || [:RUBY_EVENT_B_CALL,:RUBY_EVENT_LINE,:RUBY_EVENT_B_RETURN].include?(op)
        next ".receiver" if op == [:putself]
        next ".leave" if op == [:leave]
        if Array === op && op.first == :opt_send_without_block
          data = op.last
          throw :unsupported unless op.size == 2 && Hash === data &&
            data.keys.sort == [:flag,:mid,:orig_argc] && Symbol === data[:mid] &&
            [data[:flag],data[:orig_argc]].all? { |n| Integer === n && n >= 0 }
          next ".send #{data[:mid].to_s.bytes} #{data[:flag]} #{data[:orig_argc]}"
        end
        # Only the setup prefix may contain unmodeled instructions.
        catch(:unsupported) { ".arg (#{operand_insn(op)})" } || ".other"
      end
    end

    def source_span(block)
      loc = block.location
      [loc.start_line,loc.start_column,loc.end_line,loc.end_column]
    end

    # Traverse the compiled tree independently of GenSpecInput's location index.
    def block_table(root,examples)
      wanted = examples.to_h { |block| [source_span(block),true] }
      rows = []
      queue = [root]
      queue.each do |iseq|
        iseq.each_child { |child| queue << child }
        frame = iseq.to_a
        next unless frame[9] == :block
        span = frame[4][:code_location]
        throw :unsupported unless Array === span && span.size == 4 &&
          span.all? { |n| Integer === n && n >= 0 }
        body = "none"
        if wanted.key?(span)
          body = "(some (#{frame[10].size}, [#{frame_ops(frame).join(', ')}]))"
        end
        rows << "  BlockEntry.mk #{span} #{body},"
      end
      "def blockTable : List BlockEntry := [\n#{rows.join("\n")}\n]\n"
    end

    def claim(i,block,frame)
      outer = block.body.body.last
      matcher = outer.arguments.arguments.first
      throw :unsupported unless Prism::CallNode === matcher && !matcher.receiver && !matcher.block
      args = matcher.arguments&.arguments || []
      throw :unsupported if args.empty?
      slots = block.locals.each_with_index.to_h
      terms = args.map { |arg| term(arg,slots) }
      projection = frame_ops(frame)
      selected = "selectBlock blockTable #{source_span(block)}"
      offsets = "byteSpan lineWidths #{block.location.start_offset} #{block.location.end_offset}"
      names = "#{matcher.name.to_s.bytes} #{outer.name.to_s.bytes}"
      extract = "extractOperands frameOps#{i} #{matcher.name.to_s.bytes} #{outer.name.to_s.bytes} sourceArgs#{i}.length"
      raw = labeled = operands = nil
      ops = GenArgumentCode.program(block,frame) do |original,fragment|
        raw = original.map { |op| [".dup",".pop"].include?(op) ? op : ".plain (#{opcode(op)})" }
        labeled = labeled_ops(fragment,raw)
        operands = fragment.map { |op| operand_insn(op) }
      end.map { |op| opcode(op) }
      <<~LEAN
        def actualOps#{i} : List Insn := [#{ops.join(", ")}]
        def sourceArgs#{i} : List Term := [#{terms.join(", ")}]
        set_option maxRecDepth 4096 in
        theorem opcodeAgreement#{i} :
            decode actualOps#{i} #{ops.size+1} 0 = some (sourceArgs#{i}.foldr compileTerm .done) := by decide
        theorem argumentPreservation#{i} (env : Env) (stack : Stack) :
            (decode actualOps#{i} #{ops.size+1} 0).bind (fun code => execute env code stack) =
              evalList env sourceArgs#{i} stack := by
          rw [opcodeAgreement#{i}]
          exact list_correct env sourceArgs#{i} stack
        def rawOps#{i} : List RawInsn := [#{raw.join(", ")}]
        set_option maxRecDepth 4096 in
        theorem normalizationAgreement#{i} :
            decodeRaw rawOps#{i} #{raw.size+1} 0 [] = decode actualOps#{i} #{ops.size+1} 0 := by decide
        theorem rawArgumentPreservation#{i} (env : Env) (stack : Stack) :
            (decodeRaw rawOps#{i} #{raw.size+1} 0 []).bind (fun code => execute env code stack) =
              evalList env sourceArgs#{i} stack := by
          rw [normalizationAgreement#{i}]
          exact argumentPreservation#{i} env stack
        def labeledOps#{i} : List LabeledInsn := [#{labeled.join(", ")}]
        set_option maxRecDepth 4096 in
        theorem labelAgreement#{i} : resolveLabels labeledOps#{i} = some rawOps#{i} := by decide
        theorem labeledArgumentPreservation#{i} (env : Env) (stack : Stack) :
            ((resolveLabels labeledOps#{i}).bind (fun xs => decodeRaw xs #{raw.size+1} 0 [])).bind
              (fun code => execute env code stack) = evalList env sourceArgs#{i} stack := by
          rw [labelAgreement#{i}]
          exact rawArgumentPreservation#{i} env stack
        def operands#{i} : List OperandInsn := [#{operands.join(", ")}]
        set_option maxRecDepth 4096 in
        theorem operandAgreement#{i} :
            translateOperands #{frame[10].size} operands#{i} = some labeledOps#{i} := by decide +kernel
        theorem operandPreservation#{i} (env : Env) (stack : Stack) :
            (((translateOperands #{frame[10].size} operands#{i}).bind resolveLabels).bind
              (fun xs => decodeRaw xs #{raw.size+1} 0 [])).bind
              (fun code => execute env code stack) = evalList env sourceArgs#{i} stack := by
          exact liftOperands (translateOperands #{frame[10].size} operands#{i}) labeledOps#{i}
            #{raw.size+1} env stack sourceArgs#{i} operandAgreement#{i}
            (labeledArgumentPreservation#{i} env stack)
        def frameOps#{i} : List FrameOp := [#{projection.join(", ")}]
        set_option maxRecDepth 4096 in
        theorem frameAgreement#{i} : #{extract} = some operands#{i} := by decide +kernel
        theorem framePreservation#{i} (env : Env) (stack : Stack) :
            (frameCode (#{extract}) #{frame[10].size} #{raw.size+1}).bind
              (fun code => execute env code stack) = evalList env sourceArgs#{i} stack := by
          exact liftFrame (#{extract}) operands#{i} #{frame[10].size} #{raw.size+1} env stack
            sourceArgs#{i} frameAgreement#{i} (operandPreservation#{i} env stack)
        set_option maxRecDepth 4096 in
        theorem siteAgreement#{i} :
            #{selected} = some (#{frame[10].size}, frameOps#{i}) := by decide +kernel
        theorem sitePreservation#{i} (env : Env) (stack : Stack) :
            (siteCode (#{selected}) #{names} sourceArgs#{i}.length #{raw.size+1}).bind
              (fun code => execute env code stack) = evalList env sourceArgs#{i} stack := by
          exact liftSite (#{selected}) #{frame[10].size} frameOps#{i} #{names}
            #{raw.size+1} env stack sourceArgs#{i} siteAgreement#{i} (framePreservation#{i} env stack)
        set_option maxRecDepth 4096 in
        theorem offsetAgreement#{i} : #{offsets} = some #{source_span(block)} := by decide +kernel
        theorem offsetPreservation#{i} (env : Env) (stack : Stack) :
            (siteCode ((#{offsets}).bind (selectBlock blockTable)) #{names}
              sourceArgs#{i}.length #{raw.size+1}).bind
              (fun code => execute env code stack) = evalList env sourceArgs#{i} stack := by
          exact liftOffsets (#{offsets}) #{source_span(block)} blockTable #{names}
            #{raw.size+1} env stack sourceArgs#{i} offsetAgreement#{i} (sitePreservation#{i} env stack)
      LEAN
    end

    def check(source,dir)
      unknown = {"status"=>"unknown","reason"=>"unsupported_argument_translation"}
      catch(:unsupported) do
        parsed = Prism.parse(source)
        return unknown unless parsed.success?
        scanner = GenSpecInput.new
        scanner.visit(parsed.value)
        return unknown if scanner.examples.empty?
        root = RubyVM::InstructionSequence.compile(source)
        frames = scanner.frames(root)
        claims = scanner.examples.each_with_index.map do |block,i|
          loc = block.location
          throw :unsupported unless source.byteslice(loc.start_offset...loc.end_offset).b == block.slice.b
          location = scanner.extract(block,frames).last.fetch("location")
          claim(i,block,frames.fetch(location).first)
        end
        model = File.read(File.expand_path("../../Rails/GenConditionalArguments.lean.inc",__dir__),encoding:"UTF-8")
        model += "\n" + File.read(File.expand_path("../../Rails/GenShortCircuit.lean.inc",__dir__),encoding:"UTF-8")
        model += "\n" + File.read(File.expand_path("../../Rails/GenRawArguments.lean.inc",__dir__),encoding:"UTF-8")
        model += "\n" + File.read(File.expand_path("../../Rails/GenArgumentLabels.lean.inc",__dir__),encoding:"UTF-8")
        model += "\n" + File.read(File.expand_path("../../Rails/GenArgumentOperands.lean.inc",__dir__),encoding:"UTF-8")
        model += "\n" + File.read(File.expand_path("../../Rails/GenArgumentFrame.lean.inc",__dir__),encoding:"UTF-8")
        model += "\n" + File.read(File.expand_path("../../Rails/GenArgumentSites.lean.inc",__dir__),encoding:"UTF-8")
        model += "\n" + File.read(File.expand_path("../../Rails/GenArgumentOffsets.lean.inc",__dir__),encoding:"UTF-8")
        widths = source.b.split("\n",-1).map(&:bytesize)
        model += "\ndef lineWidths : List Nat := #{widths}\n"
        model += "\n" + File.read(File.expand_path("../../Rails/GenGuardCase.lean.inc",__dir__),encoding:"UTF-8")
        text = GenAudit.base("GenArgumentPreservation") + "\n" + model +
               "\nopen ArgumentPreservation ArgumentPreservation.Conditional\n" + block_table(root,scanner.examples) + claims.join("\n")
        proof = GenAudit.verify(dir,"conditional_arguments.lean",text)
        return proof.merge("scope"=>"integer_argument_translation","examples"=>claims.size,
                           "sha256_source"=>Digest::SHA256.hexdigest(source),"whole_program"=>"unknown")
      end
      unknown
    rescue SyntaxError, ArgumentError, EncodingError, SystemCallError
      unknown
    end
  end
end

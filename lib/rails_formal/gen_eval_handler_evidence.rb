# frozen_string_literal: true

module RailsFormal
  # Serialize the original ISeq, without reusing the extractor's labels,
  # normalized instructions, or slot remapping.
  module GenEvalHandlerEvidence
    MODEL = File.read(File.join(__dir__,"eval_handlers.lean"),encoding:"UTF-8").freeze
    module_function

    def label(id)
      Integer(id.to_s.delete_prefix("label_"),10)
    end

    def body(seq)
      terms = seq.fetch(13).filter_map do |item|
        next if Integer === item || (Symbol === item && item.to_s.start_with?("RUBY_EVENT_"))
        next ".mark #{label(item)}" if Symbol === item
        op,arg = item
        name = op.to_s.dump
        case arg
        when Hash
          ".send #{name} #{arg.fetch(:mid).to_s.dump} #{arg.fetch(:flag)} #{arg.fetch(:orig_argc)}"
        when Integer then ".arg #{name} (#{arg})"
        when String then ".script #{arg.bytes.inspect}"
        when Symbol then ".branch #{label(arg)}"
        when Array then ".constant #{arg.fetch(0).to_s.dump}"
        when nil then ".op #{name}"
        end
      end
      "[#{terms.join(',')}]"
    end

    def eval_body(seq)
      render_body(raw_instructions(seq))
    end

    def raw_instructions(seq)
      seq.fetch(13).filter_map do |item|
        next if Integer === item || (Symbol === item && item.to_s.start_with?("RUBY_EVENT_"))
        return unless Array === item && Symbol === item.first
        item.map do |arg|
          case arg
          when Symbol then arg.to_s
          when Hash then arg.transform_keys(&:to_s).transform_values { |v| Symbol === v ? v.to_s : v }
          else arg
          end
        end
      end
    end

    # Runtime JSON contains data only. Render Lean in the audit process.
    def render_body(raw)
      return unless Array === raw && raw.size.between?(1,256)
      terms = raw.map do |item|
        return unless Array === item && String === item.first && item.first.match?(/\A[a-zA-Z0-9_]{1,64}\z/)
        op,arg,depth = item
        name = op.dump
        if %w[getlocal setlocal].include?(op)
          return unless item.size == 3 && [arg,depth].all? { |n| Integer === n && n.between?(0,65535) }
          ".localOp #{name} #{arg} #{depth}"
        elsif item.size == 1
          ".op #{name}"
        elsif item.size == 2 && Integer === arg && arg.bit_length <= 1024
          ".arg #{name} (#{arg})"
        elsif item.size == 2 && Hash === arg && arg.size == 3
          mid,flag,argc = arg.values_at("mid","flag","orig_argc")
          return unless String === mid && mid.match?(/\A[a-zA-Z0-9_+@~*%&|^\/-]{1,32}\z/)
          return unless flag.eql?(16) && [0,1].any? { |n| n.eql?(argc) }
          ".send #{name} #{mid.dump} #{flag} #{argc}"
        else
          return
        end
      end
      "[#{terms.join(',')}]"
    end

    def declarations(seq,text)
      entries = seq.fetch(12).map do |kind,child,a,b,c,depth|
        "(#{kind.to_s.dump},#{label(a)},#{label(b)},#{label(c)},#{depth},#{child ? body(child) : '[]'})"
      end
      MODEL + <<~LEAN

        def rawCaller : EvalScope.Caller := (#{body(seq)},[#{entries.join(',')}])
        def decodedCaller := EvalScope.decodeHandlers #{seq.fetch(10).size} #{text.bytes.inspect} rawCaller
      LEAN
    end
  end
end

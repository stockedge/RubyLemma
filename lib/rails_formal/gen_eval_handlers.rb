# frozen_string_literal: true

module RailsFormal
  # Terminal implicit eval with straight-line integer rescue/ensure arms.
  # Keep catch-table extraction separate from the proof of eval's body.
  class GenEvalHandlers
    def self.extract(seq,id,text)
      catch(:unsupported_handler) { new.extract(seq,id,text) }
    rescue IndexError,KeyError,TypeError,NoMethodError,ArgumentError
      nil
    end

    def extract(seq,id,text)
      check(seq[9] == :method && seq[4][:node_ids][2] == id)
      @size = seq[10].size
      code,labels = split(seq)
      check(code.size <= 256 && code.first == [:putself] && code.last == [:leave])
      check(%i[putstring putchilledstring putobject].include?(code[1].first) &&
        code[1].size == 2 && String === code[1][1] && code[1][1].b == text.b)
      check(code[2].eql?([:opt_send_without_block,{mid: :eval,flag:20,orig_argc:1}]))
      entries = seq[12].dup
      check([[:rescue,:retry],[:ensure],[:rescue,:retry,:ensure]].include?(entries.map(&:first)))
      resume = 3
      if entries.first.first == :rescue
        row,retry_row = entries.shift(2)
        _,child,start,stop,dest,depth = row
        check(row.size == 6 && depth == 0 && code[3] == [:nop])
        check(labels.values_at(start,stop,dest) == [0,3,4])
        check(retry_row == [:retry,nil,stop,dest,start,0])
        recovery = rescue_code(child)
        resume = 4
      end
      if entries.empty?
        check(code.size == resume+1)
      else
        row = entries.fetch(0)
        _,child,start,stop,dest,depth = row
        check(row.size == 6 && depth == 1 && labels.values_at(start,stop,dest) == [0,resume,code.size-1])
        cleanup = ensure_code(child,code[resume...-1])
      end
      {"status"=>"extracted","recovery"=>recovery,"cleanup"=>cleanup,
       "protected_end"=>3,"resume"=>resume,"assumption"=>"standard ZeroDivisionError matching"}
    end

    private

    def check(ok)
      throw :unsupported_handler,nil unless ok
    end

    def split(seq)
      ops,labels = [],{}
      seq.fetch(13).each do |item|
        case item
        when Array then ops << item
        when Integer then next
        when Symbol
          next if item.to_s.start_with?("RUBY_EVENT_")
          check(item.to_s.match?(/\Alabel_\d+\z/) && !labels.key?(item))
          labels[item] = ops.size
        else check(false)
        end
      end
      [ops,labels]
    end

    def child_code(child,kind)
      check(child[9] == kind && child[10] == [:$!] && child[12].empty?)
      ops,labels = split(child)
      check(ops.size <= 256 && ops.last(2) == [[:getlocal_WC_0,3],[:throw,0]])
      [ops[0...-2],labels]
    end

    def rescue_code(child)
      ops,labels = child_code(child,:rescue)
      check(ops.take(3) == [[:getlocal_WC_0,3],[:opt_getconstant_path,[:ZeroDivisionError]],[:checkmatch,3]])
      branch = ops.fetch(3)
      check(branch.size == 2 && branch.first == :branchunless && labels.fetch(branch.last) == ops.size)
      check(ops.last == [:leave])
      normalize(ops[4...-1],1)
    end

    def ensure_code(child,inline)
      ops,_ = child_code(child,:ensure)
      code = normalize(ops,0)
      check(code == normalize(inline,0,inline:true))
      code
    end

    def normalize(ops,expected,inline:false)
      mapped = ops.map do |ins|
        op,slot = ins
        if %i[getlocal_WC_1 setlocal_WC_1 getlocal_WC_0 setlocal_WC_0].include?(op)
          check(ins.size == 2 && Integer === slot && slot.between?(3,@size+2))
          check(op.to_s.end_with?(inline ? "_0" : "_1"))
          [op.to_s.start_with?("get") ? :getlocal_WC_0 : :setlocal_WC_0,slot]
        else
          check(!%i[getlocal setlocal].include?(op))
          arity = %i[dup pop putobject_INT2FIX_0_ putobject_INT2FIX_1_].include?(op) ? 1 : 2
          check(ins.size == arity)
          ins
        end
      end
      code = GenEvalScope.normalize({13=>mapped})
      check(code)
      height = 0
      code.each do |op,*|
        case op
        when "inner_read","push" then height += 1
        when "inner_write","pop" then check(height >= 1); height -= 1
        when "dup" then check(height >= 1); height += 1
        when *GenEvalScope::UNARY.values then check(height >= 1)
        when *GenEvalScope::OPS.values.map(&:last) then check(height >= 2); height -= 1
        else check(false)
        end
      end
      check(height == expected)
      # Cleanup's ordinary value is ignored by EvalScope.finish.
      code << ["push",0] if expected.zero?
      code << ["leave"]
    end
  end
end

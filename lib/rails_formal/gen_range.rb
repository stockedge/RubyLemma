# frozen_string_literal: true
module RailsFormal
  module GenRange
    module_function
    METHODS = %i[cover? include? member? === between?].freeze

    def source(test,names,yes,no,&arithmetic)
      args = test.arguments&.arguments
      return unless args
      if test.name == :between?
        return unless args.size == 2
        low,high = args
        value = test.receiver
        exclusive = false
      else
        range = test.receiver
        while Prism::ParenthesesNode === range
          return unless Prism::StatementsNode === range.body && range.body.body.one?
          range = range.body.body.first
        end
        return unless Prism::RangeNode === range && args.one?
        low,high = range.left,range.right
        exclusive = range.exclude_end?
        value = args.first
      end
      lo = arithmetic.call(low,names) if low
      hi = arithmetic.call(high,names) if high
      v = arithmetic.call(value,names)
      return unless v && (lo || !low) && (hi || !high) && (lo || hi)
      ["interval",lo,hi,exclusive,v,yes,no]
    end

    # Each normalized stack operand owns a contiguous, straight-line slice.
    def operands(code)
      stack = []
      code.each do |ins|
        if ins == [:putnil]
          stack << nil
          next
        end
        op = GenBranch.normalize([ins]).first
        if Integer === op || Array === op || op == "arg"
          stack << [op]
        elsif %w[negate magnitude].include?(op)
          raise ArgumentError unless stack.last
          stack.last << op
        else
          right = stack.pop
          raise ArgumentError unless right && stack.last
          stack.last.concat(right) << op
        end
      end
      stack
    end

    def decode(cmp,code,yes,no)
      mid = cmp[1][:mid]
      argc = mid == :between? ? 2 : 1
      return unless cmp == [:opt_send_without_block,{mid:mid,flag:16,orig_argc:argc}]
      if mid == :between?
        parts = operands(code)
        return unless parts.size == 3 && parts.all?
        value,lo,hi = parts
        exclusive = false
      else
        if code.first&.first == :putobject && Range === code.first[1]
          return unless code.first.size == 2
          range = code.first[1]
          return unless [range.begin,range.end].compact.all?(Integer)
          lo = [range.begin] unless range.begin.nil?
          hi = [range.end] unless range.end.nil?
          exclusive = range.exclude_end?
          tail = code.drop(1)
        else
          pos = code.index { |i| i.first == :newrange }
          return unless pos && code[pos].size == 2 && [0,1].include?(code[pos].last) && Integer === code[pos].last
          bounds = operands(code.take(pos))
          return unless bounds.size == 2
          lo,hi = bounds
          exclusive = code[pos].last == 1
          tail = code.drop(pos+1)
        end
        parts = operands(tail)
        return unless parts.size == 1 && parts.first && (lo || hi)
        value = parts.first
      end
      ["interval",lo,hi,exclusive,value,yes,no]
    end

    # A case retains its subject below each range and copies it with topn.
    # Every target, including the fallback, must pop that retained subject.
    def case_code(body,budget)
      code = body.dup
      tests = []
      subject = nil
      until code.first == [:pop]
        at = code.index([:topn,1])
        return unless at && at.positive? && tests.size < 64
        prefix = code.shift(at)
        copy,send,jump = code.shift(3)
        return unless copy == [:topn,1] && send == [:opt_send_without_block,{mid: :===,flag:20,orig_argc:1}] &&
          Array === jump && jump.size == 2 && jump.first == :branchif && Symbol === jump.last
        item = prefix.pop
        return unless Array === item
        args = operands(prefix)
        subject = args.shift if tests.empty?
        return unless subject
        if item.first == :newrange
          return unless args.size == 2 && args.any? && item.size == 2 && [0,1].any? { |i| i.eql?(item.last) }
          test = ["interval",*args,item.last == 1,subject]
        elsif item.first == :putobject && item.size == 2 && Range === item.last
          range = item.last
          return unless args.empty? && [range.begin,range.end].compact.all?(Integer)
          test = ["interval",range.begin && [range.begin],range.end && [range.end],range.exclude_end?,subject]
        else
          n = GenBranch.normalize([item]).first
          return unless args.empty? && Integer === n
          test = ["branch",subject+[n],"eq"]
        end
        tests << [test,jump.last]
      end
      blocks = {}
      label = nil
      loop do
        return unless code.shift == [:pop] && !blocks.key?(label)
        last = code.index([:leave])
        return unless last
        part = code.shift(last+1)
        return unless part.all?(Array) && (blocks[label] = GenBranch.decode(part,budget))
        break if code.empty?
        label = code.shift
        return unless Symbol === label
      end
      return unless blocks.keys.compact.sort == tests.map(&:last).uniq.sort
      tests.reverse_each.reduce(blocks.fetch(nil)) { |tail,(test,target)| test+[blocks.fetch(target),tail] }
    end

    def render(tree,code)
      _,lo,hi,exclusive,value,yes,no = tree
      raise ArgumentError unless [true,false].include?(exclusive)
      expr = GenJoint.method(code ? :instructions : :expression)
      branch = GenBranch.method(code ? :render_code : :render_source)
      bounds = [lo,hi].map { |b| b ? "(some #{expr.call(b)})" : "none" }
      "(.#{code ? 'rangeTest' : 'interval'} #{bounds.join(' ')} #{exclusive} #{expr.call(value)} " \
        "#{branch.call(yes)} #{branch.call(no)})"
    end
  end
end

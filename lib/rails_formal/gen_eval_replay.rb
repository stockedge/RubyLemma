# frozen_string_literal: true

module RailsFormal
  # Replay only the normalized integer instructions. Never execute application
  # code or serialize observed values. Slot indices are relative to each frame.
  class GenEvalReplay
    METHODS = {"add"=>:+,"sub"=>:-,"mul"=>:*,"floorDiv"=>:/,"floorMod"=>:%,
               "bitAnd"=>:&, "bitOr"=>:|, "bitXor"=>:^,
               "eq"=>:==,"le"=>:<=,"ge"=>:>=}.transform_values do |name|
      method = Integer.instance_method(name)
      method if method.owner.equal?(Integer) && method.original_name == name && !method.source_location
    end.freeze

    MAX = (1 << 4096) - 1
    MIN = -(1 << 4096)

    def self.bounded?(value)
      Integer === value && METHODS["le"] && METHODS["ge"] &&
        METHODS["le"].bind_call(value,MAX) && METHODS["ge"].bind_call(value,MIN)
    end

    def self.same?(left,right)
      return left.nil? && right.nil? unless left && right
      METHODS["eq"].bind_call(left,right)
    end

    def self.matches?(left,right)
      left && right && left.first == right.first &&
        left.last.each_index.all? { |i| same?(left.last[i],right.last[i]) }
    end

    Fault = Struct.new(:operation,:index,:after,:locals)

    def self.snapshot(input,layout,frames)
      names,values = input
      expected = values.dup
      layout.each_with_index do |row,d|
        row.each_with_index { |index,j| expected[index] = frames[d+1][j] if index }
      end
      [names,expected]
    end

    def self.predict(scope,input,layout,faults:false)
      return unless input && METHODS.values.all?
      names,values = input
      locals = Array.new(scope.fetch("inner_size"))
      frames = [locals] + layout.map { |row| row.map { |index| values.fetch(index) if index } }
      stack = []
      code = scope.fetch("code")
      code.each_with_index do |(op,n,depth),i|
        case op
        when "push" then stack << n
        when "dup" then stack << stack.fetch(-1)
        when "pop" then return unless stack.pop
        when "successor","nextInt","predecessor","positive","negate","complement","absolute","magnitude"
          return unless n.nil? && depth.nil? && bounded?(x = stack.pop)
          result = case op
                   when "successor","nextInt" then METHODS["add"].bind_call(x,1)
                   when "predecessor" then METHODS["sub"].bind_call(x,1)
                   when "absolute","magnitude"
                     METHODS["ge"].bind_call(x,0) ? x : METHODS["sub"].bind_call(0,x)
                   when "positive" then x
                   when "negate" then METHODS["sub"].bind_call(0,x)
                   when "complement" then METHODS["sub"].bind_call(-1,x)
                   end
          return unless bounded?(result)
          stack << result
        when "add","sub","mul","floorDiv","floorMod","bitAnd","bitOr","bitXor"
          right,left = stack.pop,stack.pop
          return unless left && right
          if %w[floorDiv floorMod].include?(op) && same?(right,0)
            return unless faults
            return Fault.new(op,i,snapshot(input,layout,frames),locals)
          end
          result = METHODS.fetch(op).bind_call(left,right)
          return unless bounded?(result)
          stack << result
        when "leave"
          return unless stack.one? && i == code.size-1
          return [stack.first,snapshot(input,layout,frames),locals]
        when "read","write","inner_read","outer_read","inner_write","outer_write"
          depth ||= op.start_with?("outer") ? 1 : 0
          return if depth.negative?
          frame = frames.fetch(depth)
          return unless n.between?(3,frame.size+2)
          pos = frame.size+2-n
          if op.end_with?("read")
            return unless frame[pos]
            stack << frame[pos]
          else
            return if stack.empty? || (depth.positive? && !layout[depth-1][pos])
            frame[pos] = stack.pop
          end
        else return
        end
      end
      nil
    rescue IndexError,KeyError,TypeError,ArgumentError
      nil
    end
  end
end

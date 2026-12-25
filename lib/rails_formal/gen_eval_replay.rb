# frozen_string_literal: true

module RailsFormal
  # Replay only the normalized integer instructions. Never execute application
  # code or serialize observed values. Slot indices are relative to each frame.
  class GenEvalReplay
    METHODS = {"add"=>:+,"sub"=>:-,"mul"=>:*, "eq"=>:==,"le"=>:<=,"ge"=>:>=}.transform_values do |name|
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

    def self.predict(scope,input,layout)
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
        when "add","sub","mul"
          right,left = stack.pop,stack.pop
          return unless left && right
          result = METHODS.fetch(op).bind_call(left,right)
          return unless bounded?(result)
          stack << result
        when "leave"
          return unless stack.one? && i == code.size-1
          expected = values.dup
          layout.each_with_index do |row,d|
            row.each_with_index { |index,j| expected[index] = frames[d+1][j] if index }
          end
          return [stack.first,[names,expected],locals]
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

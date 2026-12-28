module RailsFormal
  class GenTransactionExpr
    attr_reader :value, :tree, :size, :depth

    def self.input(n, i)
      new(n, ["var", i], 1)
    end

    def self.literal(n)
      new(n, ["lit", n], 1)
    end

    def initialize(value, tree, size, depth = 1)
      @value = value
      @tree = tree
      @tree.freeze if @tree
      @size = size
      @depth = depth
      freeze
    end

    def +(other)
      combine(other, :+, "+")
    end

    def -(other)
      combine(other, :-, "-")
    end

    def *(other)
      combine(other, :*, "*")
    end

    def -@
      self.class.literal(0) - self
    end

    def bit_length
      value.bit_length
    end

    private

    def combine(other, operation, label)
      new_value = value.public_send(operation, other.value)
      new_size = size + other.size + 1
      new_depth = 1 + [depth, other.depth].max

      if tree.nil? || other.tree.nil? || new_size > 255 || new_depth > 48
        self.class.new(new_value, nil, [new_size, 255].min, new_depth)
      else
        self.class.new(new_value, [label, tree, other.tree], new_size, new_depth)
      end
    end
  end
end

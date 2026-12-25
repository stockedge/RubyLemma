# Hash literal ** expansion copies the payload without dispatching initialize_copy.
class Hash
  def initialize_copy(other)
    puts "unexpected initialize_copy"
    super
  end
end

source = { a: 1 }
expanded = { **source }
p expanded

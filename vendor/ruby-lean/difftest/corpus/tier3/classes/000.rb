module ScopedParentCase
  class Parent
    def value = :parent
  end
end

class ScopedParentCase::Child < ScopedParentCase::Parent
  def value = [:child, super]
end

puts ScopedParentCase::Child.new.value.inspect

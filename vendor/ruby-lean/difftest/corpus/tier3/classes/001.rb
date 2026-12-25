module ScopedParentCase
  class ParentOne; end
  class ParentTwo; end
  class Child < ParentOne; end
end

class ScopedParentCase::Child < ScopedParentCase::ParentTwo; end

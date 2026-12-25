$scoped_class_order = []

module ScopedClassOrder; end

def scoped_class_namespace
  $scoped_class_order << :namespace
  ScopedClassOrder
end

def scoped_class_parent
  $scoped_class_order << :superclass
  Object
end

class scoped_class_namespace::Child < scoped_class_parent; end
puts $scoped_class_order.inspect

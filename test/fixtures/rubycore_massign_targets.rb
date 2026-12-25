$events = []

class MAssignTarget
  def []=(index, value)
    $events << [:indexed_write, index, value]
  end

  def field=(value)
    $events << [:field_write, value]
  end
end

def indexed_target
  $events << :index_receiver
  MAssignTarget.new
end

def index_value
  $events << :index_argument
  0
end

def field_target
  $events << :field_receiver
  MAssignTarget.new
end

def rhs_values
  $events << :rhs
  [10, 20]
end

indexed_target()[index_value()], field_target().field = rhs_values()
p $events

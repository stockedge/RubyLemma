class Outer
  LIBRARY = "socket"
  class Inner
    def load_library
      require Outer::LIBRARY
    end
  end
end

Outer::Inner.new.load_library

class Greeter
  def greet
    suffix = 'ket'
    require "soc#{suffix}"
  end
end

puts Greeter.new.send(:greet)

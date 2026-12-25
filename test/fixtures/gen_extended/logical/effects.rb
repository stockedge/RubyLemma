class Booking
  def self.count = @count || 0
  def self.reserve(n)
    @count = count + n
  end
end

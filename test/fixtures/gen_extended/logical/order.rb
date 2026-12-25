class Stream
  def self.run(n)
    n.times { step }
    finish
    audit
  end
end

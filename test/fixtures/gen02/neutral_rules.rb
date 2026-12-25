# frozen_string_literal: true

# Neutral GEN-02.W1 integration fixture. No Rails, database, network, or real data.
class NeutralAmountRule
  def self.approve?(amount)
    amount.is_a?(Integer) && amount >= 0 && amount <= 1000
  end

  def self.fee?(amount)
    amount / 10
  end

  def self.pair?(left, right)
    left + right
  end
end

class NeutralLeaveRule
  def self.approve?(days)
    days.is_a?(Integer) && days >= 0 && days <= 5
  end
end

class NeutralStateRule
  def initialize(stage)
    @stage = stage
  end

  def approve?(amount)
    @stage == :submitted && amount.is_a?(Integer) && amount >= 0 && amount <= 1000
  end
end

class NeutralTypeRule
  def self.sign?(value)
    if value.is_a?(Integer)
      value > 0
    elsif value == true || value == false
      value
    else
      false
    end
  end
end

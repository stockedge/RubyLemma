# frozen_string_literal: true

class Gen09W1Validation
  def self.valid_quantity?(quantity)
    raise ArgumentError, "quantity must be an Integer" unless quantity.is_a?(Integer)

    quantity >= 1 && quantity <= 50
  end
end

# frozen_string_literal: true

# Neutral RSpec-shaped fixture text. It is hashed as a test artifact and is not
# an assertion that any specific RSpec runner executed in this environment.
RSpec.describe "within_balance" do
  it "accepts used leave not exceeding the total" do
    expect(within_balance?(1, 2)).to be(true)
  end
end

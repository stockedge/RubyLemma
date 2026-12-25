class ExamplePrice
  def self.convert(n) = (n - 2) * 3
  def self.unused
    eval("def hidden(n) = n + 4")
  end
  def self.dynamic(text)
    eval(text)
  end
end

RSpec::Matchers.define :has_digits do |digits|
  match { |v| v.abs.digits.reverse.join == digits }
end

RSpec.describe ExamplePrice do
  it { expect(ExamplePrice.convert(7)).to has_digits("15") }
  it { expect(ExamplePrice.dynamic("3 * 4")).to eq(12) }
  it do
    factor = 7
    ExamplePrice.dynamic("def self.scale(n) = n * #{factor}")
    expect(ExamplePrice.scale(4)).to eq(28)
  end
end

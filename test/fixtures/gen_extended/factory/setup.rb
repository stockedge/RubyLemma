require_relative "../../gen09/w1/rails_app/config/environment"
require "active_record"
require "factory_bot"
ActiveRecord::Base.establish_connection(adapter: "sqlite3", database: ":memory:")
ActiveRecord::Base.connection.create_table(:orders) { |t| t.integer :units }
class Order < ActiveRecord::Base
  def remaining(used:) = units - used
  def self.generate(n)
    n.times { FactoryBot.create(:order) }
  end
end
FactoryBot.define do
  factory :order do
    units { 12 }
    trait :large do
      units { 30 }
    end
  end
end
if defined?(RailsFormal::GenMatcherAdapter)
  RailsFormal::GenMatcherAdapter.inputs(Order, :remaining, name: "units_used") do |obj, args|
    [obj.units, args.fetch(:used)]
  end
end

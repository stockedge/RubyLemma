require_relative "../../gen09/w1/rails_app/config/environment"
require 'active_record'
require 'active_job'
require "active_job/test_helper"
RSpec.configure { |c| c.include ActiveJob::TestHelper }
ActiveJob::Base.queue_adapter = :test
ActiveRecord::Base.establish_connection(adapter: "sqlite3", database: ":memory:")
ActiveRecord::Schema.define do
  create_table :receipts
  create_table :entries
end
class Receipt < ActiveRecord::Base; end
class Entry < ActiveRecord::Base; end
class PostJob < ActiveJob::Base
  def perform(n)
    n.times { Receipt.create!; Entry.create! }
  end
end
class Submit
  def self.run(n)
    PostJob.perform_later(n)
  end
end
class Sink
  def self.publish(n)
    first(n)
    last
  end
end

require "minitest"
module JobAssertions
  include Minitest::Assertions
  attr_writer :assertions
  def assertions = @assertions || 0
end
RSpec.configure { |c| c.include JobAssertions }

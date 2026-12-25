# frozen_string_literal: true
require "minitest/autorun"
require "tmpdir"
require "open3"
require_relative "../lib/rails_formal/gen_app"

class GenRailsProjectionTest < Minitest::Test
  def test_real_rails_sqlite_and_projected_observables
    Dir.mktmpdir do |dir|
      env = File.expand_path("fixtures/gen09/w1/rails_app/config/environment", __dir__)
      File.binwrite(File.join(dir, "setup.rb"), <<~RUBY)
        require #{env.inspect}
        require "active_record"
        ActiveRecord::Base.establish_connection(adapter: "sqlite3", database: ":memory:")
        ActiveRecord::Base.connection.create_table(:tickets) { |t| t.integer :position }
        class Ticket < ActiveRecord::Base
          def self.issue(n)
            raise ArgumentError if n < 0
            n.times { |i| create!(position: i) }
          end
        end
      RUBY
      path = File.join(dir, "ticket_spec.rb")
      File.binwrite(path, <<~SPEC)
        require_relative "setup"
        RSpec.describe Ticket do
          it { expect { Ticket.issue(2) }.to change(Ticket, :count).by(2) }
          it { expect { Ticket.issue(4) }.to change(Ticket, :count).by(4) }
          it { expect { Ticket.issue(-2) }.to raise_error(ArgumentError) }
        end
      SPEC
      run = -> { Open3.capture3(RbConfig.ruby, "-S", "rspec", path, chdir: dir) }
      out, err, status = run.call
      assert status.success?, out + err
      assert_includes out, "3 examples, 0 failures"
      app = RailsFormal::GenApp
      groups = app.analyze(dir, {}, nil)["groups"]
      assert_equal 2, groups.length
      x = {"op"=>"var", "name"=>"x"}
      rules = groups.to_h do |g|
        body = g["output"] == "Bool" ? {"op"=>"lt", "args"=>[x, {"op"=>"const","value"=>0}]} : x
        [g["id"], {"pre"=>{"op"=>"const","value"=>true}, "body"=>body}]
      end
      result = app.analyze(dir, rules, nil)
      assert_equal "proved", result["status"], result["issues"].inspect
      assert_equal 3, result.dig("counts","proved_assertions")
      File.binwrite(path, File.binread(path).sub(".by(4)", ".by(5)"))
      refute run.call.last.success?
      changed = app.analyze(dir, rules, nil)
      assert_equal "partial", changed["status"]
      assert_includes changed["groups"].map { |g| g["status"] }, "refuted"
    end
  end
end

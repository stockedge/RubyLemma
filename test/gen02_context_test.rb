require "minitest/autorun"
require_relative "../lib/rails_formal/gen01"
require_relative "../lib/rails_formal/gen02"

class Gen02ContextTest < Minitest::Test
  def test_context_and_conflicts
    source = "RSpec.describe X do; it { expect(X.f(1)).to eq(true); expect(X.f(1)).to eq(false) }; end"
    e = RailsFormal::Gen01.extract(source: source, path: "ctx.rb")
    rows = e.fetch("expectations")
    result = RailsFormal::Gen02.group(e)
    assert_equal rows.map { |r| r["id"] }.sort, result.fetch("conflicts").first.fetch("source_ids")
    %w[precondition pre_state evaluation_time].each do |key|
      different = [rows.first, rows.last.merge(key => "changed")]
      grouped = RailsFormal::Gen02.group(e.merge("expectations" => different))
      assert_equal 2, grouped["groups"].size
      assert_empty grouped["conflicts"]
      assert_equal grouped, RailsFormal::Gen02.group(e.merge("expectations" => different.reverse))
    end
  end
end
